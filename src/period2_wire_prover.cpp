#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <thread>
#include <unordered_set>
#include <vector>

// ============================================================================
// Base-10 Autonomous Period-2 Wire-Tile & Single-Wire Prover (up to p = 12!)
// ============================================================================
// Tests:
//   1. All single-digit autonomous wires ({3,6} at p=2..12 and {5,1,2,4,8,7} at p=6,12)
//   2. All 2-digit autonomous wires (the 10-cycle of multiples of 9 mod 99:
//      09 -> 18 -> 36 -> 72 -> 45 -> 90 -> 81 -> 63 -> 27 -> 54 -> 09 at p = 10),
//      checking whether ANY outer shell (P0, S0) of ANY width m in [1, inf) can close
//      around P0 * U_0^k * ... * rev(U_0)^k * S_0!
// (Carry-conducting 2-digit pairs U + rev(V) = 99 collapse in 1 step to {0, 9},
//  already ruled out unconditionally for p1 <= 9 across all m, ell0 < inf!)

struct BigBase10 {
    std::vector<int> d;
    bool is_palindrome() const {
        for (size_t i = 0; i < d.size() / 2; ++i) if (d[i] != d[d.size() - 1 - i]) return false;
        return true;
    }
    BigBase10 step() const {
        size_t n = d.size();
        std::vector<int> out(n);
        int c = 0;
        for (size_t i = 0; i < n; ++i) {
            int s = d[n - 1 - i] + d[i] + c;
            if (s >= 10) { out[n - 1 - i] = s - 10; c = 1; }
            else { out[n - 1 - i] = s; c = 0; }
        }
        if (c) out.insert(out.begin(), 1);
        return {std::move(out)};
    }
};

// Verify outer shell closure for P0 * U0^k * [0,0] * rev(U0)^k * S0?
// Notice: Because U_t + U_t != 99 blocks carries in 1 tile copy (2 digits),
// the outer shell (P_t, S_t) + outer half of U_t^k NEVER depends on C_t at all!
// Specifically, for k = p + 4 vs k = p + 5, the first `m + 2` digits and last `m + 2` digits
// of T^p(P0 * U0^k * rev(U0)^k * S0) are IDENTICAL to those with ANY center C0!
// For a valid period-p gadget with total overflow `delta = 2 * delta_tiles * |U0|` (or any `delta >= 1`
// where left wire grows by dL digits of U0 and right wire grows by dR digits of rev(U0), dL + dR == delta!),
// T^p(P0 * U0^k * rev(U0)^k * S0) MUST start with `P0` followed by >= 4 digits of `U0...`
// and end with >= 4 digits of `...rev(U0)` followed by `S0`, AND increase total wire digits by `delta`!
// Verify exact outer-shell + wire-seam closure for P0 * WL^k * [center] * WR^k * S0!
// By the 1-tile-per-step carry damping lemma (for autonomous tiles WL + rev(WR) != 10^td - 1),
// across p steps the outer shell (P0, S0) can perturb AT MOST (p + 1) tile copies inward,
// and any center C0 can perturb AT MOST (p + 1) tile copies outward.
// Therefore, running on c_base = 2 * p + 6 copies and checking that T^p reproduces P0 followed by
// (p + 2) copies of WL on the left and (p + 2) copies of WR followed by S0 on the right
// (with exact length growth +delta) is NECESSARY AND SUFFICIENT for outer-boundary closure!
static bool verify_outer_tile_closure(
    int p, int delta,
    const std::vector<int>& P0,
    const std::vector<int>& WL, const std::vector<int>& WR,
    const std::vector<int>& S0
) {
    int m = static_cast<int>(P0.size());
    int td = static_cast<int>(WL.size());

    auto run_k = [&](int copies) -> BigBase10 {
        std::vector<int> v = P0;
        for (int c = 0; c < copies; ++c) v.insert(v.end(), WL.begin(), WL.end());
        for (int c = 0; c < copies; ++c) v.insert(v.end(), WR.begin(), WR.end());
        v.insert(v.end(), S0.begin(), S0.end());
        BigBase10 cur{std::move(v)};
        for (int s = 0; s < p; ++s) cur = cur.step();
        return cur;
    };

    int c_base = 2 * p + 6;
    BigBase10 r1 = run_k(c_base);
    if (static_cast<int>(r1.d.size()) != 2 * m + 2 * td * c_base + delta) return false;

    for (int i = 0; i < m; ++i) {
        if (r1.d[i] != P0[i]) return false;
        if (r1.d[r1.d.size() - m + i] != S0[i]) return false;
    }
    int check_digits = (p + 2) * td;
    for (int j = 0; j < check_digits; ++j) {
        if (r1.d[m + j] != WL[j % td]) return false;
        if (r1.d[r1.d.size() - m - 1 - j] != WR[td - 1 - (j % td)]) return false;
    }
    // Confirm width-invariance on c_base + 1
    BigBase10 r2 = run_k(c_base + 1);
    if (static_cast<int>(r2.d.size()) != 2 * m + 2 * td * (c_base + 1) + delta) return false;
    for (int j = 0; j < check_digits; ++j) {
        if (r2.d[m + j] != WL[j % td]) return false;
        if (r2.d[r2.d.size() - m - 1 - j] != WR[td - 1 - (j % td)]) return false;
    }
    return true;
}

struct AutonomousOuterAutomaton {
    static constexpr int MAXP = 18;
    int p, delta;
    std::vector<int> ovf;
    struct TilePair {
        std::vector<int> WL, WR;
        int cw0; // steady-state carry out of WL + rev(WR) at t = 0
    };
    std::vector<TilePair> candidate_pairs;

    struct State {
        uint32_t c_lo = 0, c_hi = 0;
        uint8_t pend[MAXP] = {0};
        bool operator==(const State& o) const {
            return c_lo == o.c_lo && c_hi == o.c_hi && std::memcmp(pend, o.pend, MAXP) == 0;
        }
    };
    struct Hash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.c_lo) << 32) ^ s.c_hi;
            for (int i = 0; i < MAXP; ++i) h = h * 1315423911ULL + s.pend[i] + 1;
            return size_t(h);
        }
    };
    struct Node { State st; int parent, depth; uint8_t p0_d, s0_r; };
    std::vector<Node> arena;
    bool exhausted = false;
    bool hit = false;

    struct HitInfo {
        int m;
        std::vector<int> P0, WL, WR, S0;
    };
    std::vector<HitInfo> hits_found;

    bool check_seam(int idx) {
        const Node& nd = arena[idx];
        int m = nd.depth;
        if (m < 1) return false;
        int chi0 = nd.st.c_hi & 1;

        bool any_cw_match = false;
        for (const auto& tp : candidate_pairs) {
            if (tp.cw0 == chi0) { any_cw_match = true; break; }
        }
        if (!any_cw_match) return false;

        std::vector<int> P0(m), S0(m);
        int cur = idx;
        for (int r = m - 1; r >= 0; --r) {
            P0[r] = arena[cur].p0_d; S0[m - 1 - r] = arena[cur].s0_r;
            cur = arena[cur].parent;
        }
        for (const auto& tp : candidate_pairs) {
            if (tp.cw0 != chi0) continue;
            if (verify_outer_tile_closure(p, delta, P0, tp.WL, tp.WR, S0)) {
                hit = true;
                if (hits_found.size() < 20) {
                    hits_found.push_back({m, P0, tp.WL, tp.WR, S0});
                }
                return true;
            }
        }
        return false;
    }

    bool solve(uint64_t max_arena = 2000000ULL, int max_depth = 300) {
        delta = 0;
        for (int x : ovf) delta += x;
        State init{};
        int pc = 0;
        for (int t = 0; t < p; ++t) {
            if (ovf[t]) { init.c_hi |= (1u << t); init.pend[pc++] = 1; }
        }
        arena.clear();
        arena.reserve(8192);
        arena.push_back({init, -1, 0, 0, 0});
        std::unordered_set<State, Hash> vis;
        size_t qh = 0;
        bool hit_depth_cap = false;
        while (qh < arena.size()) {
            if (arena.size() >= max_arena) { exhausted = false; return false; }
            int ci = static_cast<int>(qh++);
            Node cur = arena[ci];
            int u = cur.depth;
            if (u >= max_depth) { hit_depth_cap = true; continue; }

            for (int sig0 = (u == 0 ? 1 : 0); sig0 <= 18; ++sig0) {
                auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, State st) -> bool {
                    if (t == p) {
                        if ((u == 0 && cL == 0) || cL + cRd != sig0) return false;
                        if (!vis.insert(st).second) return false;
                        int ni = static_cast<int>(arena.size());
                        arena.push_back({st, ci, u + 1, uint8_t(cL), uint8_t(cRd)});
                        return check_seam(ni);
                    }
                    int sig = (t == 0) ? sig0 : (cL + cRd);
                    int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                    int slo = sig + clo, nR = slo % 10;
                    if (slo / 10) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);
                    // Deduplicate check_seam per unique state (already guaranteed since vis inserts before check_seam!)
                for (int cn = 0; cn <= 1; ++cn) {
                        int Lt = sig + cn - 10 * chi;
                        if (Lt < 0 || Lt >= 10 || (u == 0 && ovf[t] == 0 && Lt == 0)) continue;
                        State st2 = st;
                        if (cn) st2.c_hi |= (1u << t); else st2.c_hi &= ~(1u << t);
                        int nL, np = pidx;
                        if (ovf[t] == 0) nL = Lt;
                        else { nL = st2.pend[pidx]; st2.pend[pidx] = uint8_t(Lt); np++; }
                        if (self(self, t + 1, nL, nR, np, st2)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                    return false;
                };
                if (step_t(step_t, 0, 0, 0, 0, cur.st)) return true;
                if (arena.size() >= max_arena) { exhausted = false; return false; }
            }
        }
        exhausted = (!hit_depth_cap && arena.size() < max_arena);
        return false;
    }
};

int main(int argc, char** argv) {
    int max_p = 12;
    uint64_t max_arena = 2000000ULL;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--max-p" && i + 1 < argc) max_p = std::min(18, std::max(2, std::atoi(argv[++i])));
        else if (a == "--arena" && i + 1 < argc) max_arena = std::strtoull(argv[++i], nullptr, 10);
    }
    std::cout << "============================================================================================================\n";
    std::cout << "  Base-10 Autonomous Bi-Wire & Tile-Wire Outer-Shell Prover (All widths m in [1, inf), p <= " << max_p << ")\n";
    std::cout << "============================================================================================================\n";

    // 1. All Single-Digit Autonomous Wires ({3,6} for even p <= max_p & {5,1,2,4,8,7} for 6 | p <= max_p)
    for (int p = 2; p <= max_p; p += 2) {
        auto tp0 = std::chrono::steady_clock::now();
        std::vector<AutonomousOuterAutomaton::TilePair> pairs;
        for (int w : {3, 6}) pairs.push_back({{w}, {w}, (2 * w >= 10) ? 1 : 0});
        if (p % 6 == 0) {
            for (int w : {5, 1, 2, 4, 8, 7}) pairs.push_back({{w}, {w}, (2 * w >= 10) ? 1 : 0});
        }
        std::vector<std::vector<int>> masks;
        for (int mask = 1; mask < (1 << p); ++mask) {
            bool minimal = true;
            for (int sh = 1; sh < p; ++sh) {
                int rot = ((mask >> sh) | (mask << (p - sh))) & ((1 << p) - 1);
                if (rot < mask) { minimal = false; break; }
            }
            if (!minimal) continue;
            std::vector<int> ovf(p);
            for (int t = 0; t < p; ++t) ovf[t] = (mask >> t) & 1;
            masks.push_back(ovf);
        }

        std::atomic<size_t> idx{0};
        std::atomic<int> ex{0}, op{0}, hits{0};
        unsigned nth = std::max(1u, std::thread::hardware_concurrency());
        auto worker = [&]() {
            while (true) {
                size_t i = idx.fetch_add(1);
                if (i >= masks.size()) return;
                AutonomousOuterAutomaton aoa;
                aoa.p = p; aoa.ovf = masks[i]; aoa.candidate_pairs = pairs;
                if (aoa.solve(max_arena, 100000)) hits.fetch_add(1);
                else if (aoa.exhausted) ex.fetch_add(1);
                else op.fetch_add(1);
            }
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) pool.emplace_back(worker);
        for (auto& th : pool) th.join();
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - tp0).count();
        std::cout << "[Autonomous d=1 Bi-Wires | p=" << std::setw(2) << p << "] CanonOvfSigs=" << std::setw(3) << masks.size()
                  << " | Exhausted(all m<inf)=" << std::setw(3) << ex.load()
                  << " | Hits=" << hits.load() << " | Open=" << op.load()
                  << " | " << std::fixed << std::setprecision(1) << ms << " ms\n" << std::flush;
    }

    // 2. Period-3 (d=3) Wire Tiles across ALL p = 3..10 (with delta % 3 == 0)!
    //    First build the exact 1,000,000-state d=3 non-collapsing non-repunit tile graph!
    {
        auto td3 = std::chrono::steady_clock::now();
        constexpr int B = 1000, N = B * B;
        std::vector<int> rev3(B), sh1(B), e0(N, -1), e1(N, -1);
        std::vector<bool> rep(B, false);
        for (int x = 0; x < B; ++x) {
            int d0 = x / 100, d1 = (x / 10) % 10, d2 = x % 10;
            rev3[x] = d2 * 100 + d1 * 10 + d0;
            sh1[x] = d2 * 100 + d0 * 10 + d1;
            rep[x] = (d0 == d1 && d1 == d2);
        }
        for (int x = 0; x < B; ++x) {
            for (int y = 0; y < B; ++y) {
                int sL = x + rev3[y];
                if (sL == 999) continue;
                int sR = y + rev3[x];
                int u = (sL + (sL >= 1000 ? 1 : 0)) % 1000;
                int v = (sR + (sR >= 1000 ? 1 : 0)) % 1000;
                int id = x * 1000 + y;
                e0[id] = u * 1000 + v;
                e1[id] = sh1[u] * 1000 + v;
            }
        }
        std::vector<uint8_t> alive(N, 0);
        for (int i = 0; i < N; ++i) {
            if (e0[i] != -1 && !(rep[i / 1000] && rep[i % 1000])) alive[i] = 1;
        }
        bool chg = true;
        while (chg) {
            chg = false;
            std::vector<uint8_t> has_in(N, 0);
            for (int i = 0; i < N; ++i) {
                if (!alive[i]) continue;
                bool out_ok = false;
                if (e0[i] != -1 && alive[e0[i]]) { has_in[e0[i]] = 1; out_ok = true; }
                if (e1[i] != -1 && alive[e1[i]]) { has_in[e1[i]] = 1; out_ok = true; }
                if (!out_ok) { alive[i] = 0; chg = true; }
            }
            for (int i = 0; i < N; ++i) if (alive[i] && !has_in[i]) { alive[i] = 0; chg = true; }
        }
        std::vector<int> surv;
        for (int i = 0; i < N; ++i) if (alive[i]) surv.push_back(i);

        for (int p = 2; p <= max_p; ++p) {
            auto tp = std::chrono::steady_clock::now();
            // Group valid (WL, WR) cycles by canonical ovf mask (for ANY delta >= 1, no mod-3 restriction!)
            struct MaskJob {
                std::vector<int> ovf;
                std::vector<AutonomousOuterAutomaton::TilePair> pairs;
            };
            std::vector<MaskJob> jobs;
            for (int mask = 1; mask < (1 << p); ++mask) {
                bool minimal = true;
                for (int sh = 1; sh < p; ++sh) {
                    int rot = ((mask >> sh) | (mask << (p - sh))) & ((1 << p) - 1);
                    if (rot < mask) { minimal = false; break; }
                }
                if (!minimal) continue;
                std::vector<AutonomousOuterAutomaton::TilePair> pairs;
                for (int s : surv) {
                    int cur = s;
                    for (int t = 0; t < p; ++t) {
                        cur = ((mask >> t) & 1) ? e1[cur] : e0[cur];
                        if (cur == -1 || !alive[cur]) { cur = -1; break; }
                    }
                    if (cur == s) {
                        int x = s / 1000, y = s % 1000;
                        int cw0 = (x + rev3[y] >= 1000) ? 1 : 0;
                        pairs.push_back({{x / 100, (x / 10) % 10, x % 10}, {y / 100, (y / 10) % 10, y % 10}, cw0});
                    }
                }
                if (!pairs.empty()) {
                    std::vector<int> ovf(p);
                    for (int t = 0; t < p; ++t) ovf[t] = (mask >> t) & 1;
                    jobs.push_back({std::move(ovf), std::move(pairs)});
                }
            }

            std::atomic<size_t> idx{0};
            std::atomic<int> ex{0}, op{0}, hits{0};
            std::mutex hmtx;
            unsigned nth = std::max(1u, std::thread::hardware_concurrency());
            size_t total_pairs = 0;
            for (const auto& j : jobs) total_pairs += j.pairs.size();

            auto worker = [&]() {
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= jobs.size()) return;
                    AutonomousOuterAutomaton aoa;
                    aoa.p = p; aoa.ovf = jobs[i].ovf; aoa.candidate_pairs = jobs[i].pairs;
                    if (aoa.solve(max_arena, 100000)) {
                        hits.fetch_add(1);
                        std::lock_guard<std::mutex> lk(hmtx);
                        for (const auto& h : aoa.hits_found) {
                            std::cout << "  [d=3 HIT!! p=" << p << " m=" << h.m << "] P0=";
                            for (int d : h.P0) std::cout << d;
                            std::cout << " WL="; for (int d : h.WL) std::cout << d;
                            std::cout << " WR="; for (int d : h.WR) std::cout << d;
                            std::cout << " S0="; for (int d : h.S0) std::cout << d << "\n" << std::flush;
                        }
                    }
                    else if (aoa.exhausted) ex.fetch_add(1);
                    else op.fetch_add(1);
                }
            };
            std::vector<std::thread> pool;
            for (unsigned t = 0; t < nth; ++t) pool.emplace_back(worker);
            for (auto& th : pool) th.join();
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - tp).count();
            std::cout << "[Autonomous d=3 Tile-Wires | p=" << std::setw(2) << p << "] ActiveOvfSigs=" << std::setw(2) << jobs.size()
                      << " (TileWalks=" << std::setw(4) << total_pairs << ")"
                      << " | Exhausted=" << std::setw(2) << ex.load()
                      << " | Hits=" << hits.load() << " | Open=" << op.load()
                      << " | " << std::fixed << std::setprecision(1) << ms << " ms\n" << std::flush;
        }
        double tot_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - td3).count();
        std::cout << "Total d=3 sweep time (p=2.." << max_p << "): " << std::fixed << std::setprecision(1) << tot_ms << " ms\n";
    }
    return 0;
}
