#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

// ============================================================================
// Exact Markov-Automaton Prover for Single-Wire Lychrel Gadgets:
//   X(k) = P_0 * (w_0)^k * S_0   (for all k >= k0, in arbitrary base b)
//
// Generalizes David Seal's 1996 Base-4 single-wire gadget:
//   103320200023 (2)^k 302333113230   (p = 6, k -> k + 3)
// to Base 10's periodic wire cycles:
//   - w0 = 3 <-> 6 (period 2, so p in {2, 4, 6, 8, 10})
//   - w0 = 5 -> 1 -> 2 -> 4 -> 8 -> 7 -> 5 (period 6, so p in {6, 12})
// AND sweeps all bases b = 3..36 for single-wire Lychrel proofs!
// ============================================================================

static char dchar(int d) {
    if (d < 10) return '0' + d;
    if (d < 36) return 'A' + (d - 10);
    return '?';
}

static std::string fmt_vec(const std::vector<int>& v, int b) {
    std::string s;
    for (size_t i = 0; i < v.size(); ++i) {
        if (b <= 36) s.push_back(dchar(v[i]));
        else { if (i) s += ":"; s += std::to_string(v[i]); }
    }
    return s;
}

struct BigBase {
    std::vector<int> d;
    bool is_palindrome() const {
        for (size_t i = 0; i < d.size() / 2; ++i) if (d[i] != d[d.size() - 1 - i]) return false;
        return true;
    }
    BigBase step(int b) const {
        size_t n = d.size();
        std::vector<int> out(n);
        int c = 0;
        for (size_t i = 0; i < n; ++i) {
            int s = d[n - 1 - i] + d[i] + c;
            out[n - 1 - i] = s % b; c = s / b;
        }
        if (c) out.insert(out.begin(), 1);
        return {std::move(out)};
    }
};

// Rigorous Inductive Verification of X(k) = P0 * (w0)^k * S0:
// Since steady-state carry inside w_t^k + w_t^k stabilizes in AT MOST 1 digit at each of the p steps
// (for 2*w_t != b - 1; or 0 digits if 2*w_t == b - 1), at most p digits of w_0^k can be eaten by boundaries.
// Therefore, checking concrete k = p + 3, p + 4, p + 5, p + 6, p + 7 proves by exact carry-transducer
// induction that T^p(X(k)) == X(k + delta) and non-palindromicity hold FOR ALL k >= p + 3
// (and we also find the smallest valid k0 >= 1!).
static bool verify_single_wire_rigorous(
    int b, int p, int delta,
    const std::vector<int>& P0, int w0, const std::vector<int>& S0,
    int& out_min_k0
) {
    if (P0.empty() || P0[0] == 0 || delta < 1) return false;
    auto build = [&](int k) {
        std::vector<int> v = P0;
        v.insert(v.end(), k, w0);
        v.insert(v.end(), S0.begin(), S0.end());
        return BigBase{std::move(v)};
    };
    int k_start = p + 3;
    for (int k = k_start; k <= k_start + 4; ++k) {
        BigBase cur = build(k);
        for (int s = 0; s < p; ++s) {
            if (cur.is_palindrome()) return false;
            cur = cur.step(b);
        }
        if (cur.d != build(k + delta).d) return false;
    }
    out_min_k0 = k_start;
    for (int k = k_start - 1; k >= 1; --k) {
        BigBase cur = build(k);
        bool ok = true;
        for (int s = 0; s < p; ++s) {
            if (cur.is_palindrome()) { ok = false; break; }
            cur = cur.step(b);
        }
        if (ok && cur.d == build(k + delta).d) out_min_k0 = k;
        else break;
    }
    return true;
}

// Find all periodic wire cycles w_0 -> w_1 -> ... -> w_{q-1} -> w_0 in base b (with 2*w_t != b - 1)
static std::vector<std::vector<int>> find_wire_cycles(int b) {
    std::vector<std::vector<int>> cycles;
    std::vector<bool> done(b, false);
    for (int start = 1; start < b - 1; ++start) {
        if (done[start]) continue;
        std::vector<int> path;
        int cur = start;
        bool valid = true;
        while (std::find(path.begin(), path.end(), cur) == path.end()) {
            if (cur == 0 || cur == b - 1 || 2 * cur == b - 1) { valid = false; break; }
            path.push_back(cur);
            int c = (2 * cur >= b) ? 1 : 0;
            cur = (2 * cur + c) % b;
        }
        if (!valid) continue;
        auto it = std::find(path.begin(), path.end(), cur);
        if (it == path.begin()) {
            for (int x : path) done[x] = true;
            cycles.push_back(path);
        }
    }
    return cycles;
}

// ============================================================================
// Exact Outside-In Markov Automaton for X_0(k) = P_0 * (w_0)^k * S_0
// ============================================================================
struct SingleWireAutomaton {
    static constexpr int MAXP = 18;
    int b, p, delta, w0;
    std::vector<int> ovf; // length p, sum(ovf) == delta >= 1
    int cw0;              // (2 * w0 >= b) ? 1 : 0

    struct State {
        uint32_t c_lo = 0, c_hi = 0, non_pal = 0;
        uint8_t pend[MAXP] = {0}; // pending MSB digits at steps with ovf[t]==1 (init to 1!)
        bool operator==(const State& o) const {
            return c_lo == o.c_lo && c_hi == o.c_hi && non_pal == o.non_pal &&
                   std::memcmp(pend, o.pend, MAXP) == 0;
        }
    };

    struct StateHash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.c_lo) << 32) ^ (uint64_t(s.c_hi) << 12) ^ s.non_pal;
            for (int i = 0; i < MAXP; ++i) h = h * 1315423911ULL + s.pend[i] + 1;
            return static_cast<size_t>(h);
        }
    };

    struct Node {
        State st;
        int parent;
        int depth;      // completed outer layers u (= m)
        uint8_t p0_d;   // P0[depth - 1] (= L[p][depth - 1])
        uint8_t s0_r;   // S0[m - depth] (= R[p][depth - 1])
    };

    std::vector<Node> arena;
    std::vector<int> sol_P0, sol_S0;
    int sol_k0 = 1;
    bool exhausted_all_m = false;

    bool try_close_wire_seam(int idx) {
        const Node& nd = arena[idx];
        int m = nd.depth;
        if (m < 1) return false;
        // At t = 0, after stripping m digits on each side, X_0(k) IS w_0^k!
        // For k >= 2, the carry OUT of w_0^k + w_0^k into P_0 + rev(S_0) MUST equal cw0!
        if ((nd.st.c_hi & 1) != cw0) return false;

        // Reconstruct the UNIQUE candidate P0 (len m) and S0 (len m) directly in O(m)!
        std::vector<int> P0(m), S0(m);
        int cur = idx;
        for (int r = m - 1; r >= 0; --r) {
            P0[r] = arena[cur].p0_d;
            S0[m - 1 - r] = arena[cur].s0_r;
            cur = arena[cur].parent;
        }
        int min_k0 = 1;
        if (verify_single_wire_rigorous(b, p, delta, P0, w0, S0, min_k0)) {
            sol_P0 = std::move(P0);
            sol_S0 = std::move(S0);
            sol_k0 = min_k0;
            return true;
        }
        return false;
    }

    bool solve(uint64_t max_arena = 800000ULL, int max_depth = 200) {
        cw0 = (2 * w0 >= b) ? 1 : 0;
        delta = 0;
        for (int x : ovf) delta += x;
        if (delta < 1 || p > MAXP) return false;

        State init{};
        int pc = 0;
        for (int t = 0; t < p; ++t) {
            if (ovf[t]) {
                init.c_hi |= (1u << t);
                init.pend[pc++] = 1; // overflow of two m-digit numbers ALWAYS prepends leading digit 1!
            }
        }

        arena.clear();
        arena.reserve(4096);
        arena.push_back({init, -1, 0, 0, 0});

        std::unordered_set<State, StateHash> visited;
        size_t qh = 0;
        bool hit_depth_cap = false;

        while (qh < arena.size()) {
            if (arena.size() >= max_arena) { exhausted_all_m = false; return false; }
            int ci = static_cast<int>(qh++);
            Node cur = arena[ci];
            int u = cur.depth;
            if (u >= max_depth) { hit_depth_cap = true; continue; }

            int sig_min = (u == 0) ? 1 : 0;
            for (int sig0 = sig_min; sig0 <= 2 * b - 2; ++sig0) {
                auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, State st) -> bool {
                    if (t == p) {
                        // At t = p, (cL, cRd) = (L[p][u], R[p][u]) = (P0[u], S0[m - 1 - u])!
                        if (u == 0 && cL == 0) return false; // P0[0] >= 1!
                        if (cL + cRd != sig0) return false;
                        // At t = 0, (L[0][u], R[0][u]) = (cL, cRd): update non_pal bit 0!
                        if (cL != cRd) st.non_pal |= 1u;

                        if (!visited.insert(st).second) return false;
                        int ni = static_cast<int>(arena.size());
                        arena.push_back({st, ci, u + 1, static_cast<uint8_t>(cL), static_cast<uint8_t>(cRd)});
                        return try_close_wire_seam(ni);
                    }

                    if (t > 0 && cL != cRd) st.non_pal |= (1u << t);
                    int sig = (t == 0) ? sig0 : (cL + cRd);
                    int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                    int slo = sig + clo;
                    int nR = slo % b;
                    if (slo / b) st.c_lo |= (1u << t);
                    else st.c_lo &= ~(1u << t);

                    for (int cn = 0; cn <= 1; ++cn) {
                        int Lt = sig + cn - b * chi;
                        if (Lt < 0 || Lt >= b) continue;
                        // Leading digit of X_{t+1} (when u == 0 and ovf[t] == 0) cannot be 0!
                        if (u == 0 && ovf[t] == 0 && Lt == 0) continue;
                        State st2 = st;
                        if (cn) st2.c_hi |= (1u << t);
                        else st2.c_hi &= ~(1u << t);
                        int nL, np = pidx;
                        if (ovf[t] == 0) nL = Lt;
                        else { nL = st2.pend[pidx]; st2.pend[pidx] = static_cast<uint8_t>(Lt); np++; }
                        if (self(self, t + 1, nL, nR, np, st2)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                    return false;
                };
                if (step_t(step_t, 0, 0, 0, 0, cur.st)) return true;
                if (arena.size() >= max_arena) { exhausted_all_m = false; return false; }
            }
        }
        exhausted_all_m = (!hit_depth_cap && arena.size() < max_arena);
        return false;
    }
};

struct SingleWireReport {
    int base = 0;
    bool proved = false;
    int p = 0, delta = 0, w0 = 0, m = 0, k0 = 1;
    std::vector<int> P0, S0;
    int total_sigs = 0, exhausted_sigs = 0, open_sigs = 0;
    double ms = 0;
};

static SingleWireReport search_single_wire_base(int b, int max_p, uint64_t arena_cap = 600000ULL) {
    auto t0 = std::chrono::steady_clock::now();
    SingleWireReport rep;
    rep.base = b;
    auto cycles = find_wire_cycles(b);
    if (cycles.empty()) {
        rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        return rep;
    }

    for (const auto& cyc : cycles) {
        int q = static_cast<int>(cyc.size());
        for (int mult = 1; q * mult <= max_p; ++mult) {
            int p = q * mult;
            // Pick one representative w0 per cycle? Wait: since ovf ranges over ALL masks (or canonical masks up to shift by q),
            // testing w0 = cyc[0] across ALL non-zero ovf masks in 1 .. (1<<p)-1 covers EVERY rotation cleanly!
            // (Up to shift by multiples of q, we only keep minimal shifts mod q!)
            int w0 = cyc[0];
            for (int mask = 1; mask < (1 << p); ++mask) {
                bool minimal = true;
                for (int sh = q; sh < p; sh += q) {
                    int rot = ((mask >> sh) | (mask << (p - sh))) & ((1 << p) - 1);
                    if (rot < mask) { minimal = false; break; }
                }
                if (!minimal) continue;

                std::vector<int> ovf(p);
                for (int t = 0; t < p; ++t) ovf[t] = (mask >> t) & 1;
                rep.total_sigs++;

                SingleWireAutomaton swa;
                swa.b = b; swa.p = p; swa.w0 = w0; swa.ovf = ovf;
                if (swa.solve(arena_cap, 250)) {
                    rep.proved = true;
                    rep.p = p; rep.delta = swa.delta; rep.w0 = w0;
                    rep.m = static_cast<int>(swa.sol_P0.size()); rep.k0 = swa.sol_k0;
                    rep.P0 = std::move(swa.sol_P0); rep.S0 = std::move(swa.sol_S0);
                    rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                    return rep;
                } else if (swa.exhausted_all_m) {
                    rep.exhausted_sigs++;
                } else {
                    rep.open_sigs++;
                }
            }
        }
    }
    rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    return rep;
}

int main(int argc, char** argv) {
    int max_p_b10 = 12;
    uint64_t arena_b10 = 1500000ULL;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--max-p" && i + 1 < argc) max_p_b10 = std::min(18, std::max(2, std::atoi(argv[++i])));
        else if (a == "--arena" && i + 1 < argc) arena_b10 = std::strtoull(argv[++i], nullptr, 10);
    }
    std::cout << "============================================================================================================\n";
    std::cout << "  Single-Wire Markov-Automaton Prover: X(k) = P0 * (w0)^k * S0\n";
    std::cout << "  1) Sanity Check on Base 4 (David Seal 1996) | 2) Deep Base 10 (p<=" << max_p_b10 << ") | 3) Sweep Bases 3..36 (p<=8)\n";
    std::cout << "============================================================================================================\n";

    // 1. Sanity check on Base 4!
    {
        auto r4 = search_single_wire_base(4, 6, 400000ULL);
        if (r4.proved) {
            std::cout << "[SANITY PASS] Base  4 | p=" << r4.p << " (k -> k+" << r4.delta << ", k>=" << r4.k0 << ")"
                      << " | m=" << r4.m << " | " << std::fixed << std::setprecision(1) << r4.ms << " ms\n"
                      << "              X(k) = " << fmt_vec(r4.P0, 4) << " (" << r4.w0 << ")^k " << fmt_vec(r4.S0, 4) << "\n\n" << std::flush;
        } else {
            std::cout << "[SANITY FAIL] Base 4 not found! (sigs=" << r4.total_sigs << ")\n\n" << std::flush;
        }
    }

    // 2. Deep Multi-Threaded Base 10 Single-Wire Check (3 <-> 6 up to p = 10, AND 5->1->2->4->8->7 up to p = 6)!
    {
        auto t0 = std::chrono::steady_clock::now();
        auto cycles = find_wire_cycles(10);
        struct Job { int w0, p; std::vector<int> ovf; };
        std::vector<Job> jobs;
        for (const auto& cyc : cycles) {
            int q = static_cast<int>(cyc.size());
            int max_p = max_p_b10;
            for (int mult = 1; q * mult <= max_p; ++mult) {
                int p = q * mult;
                for (int mask = 1; mask < (1 << p); ++mask) {
                    bool minimal = true;
                    for (int sh = q; sh < p; sh += q) {
                        int rot = ((mask >> sh) | (mask << (p - sh))) & ((1 << p) - 1);
                        if (rot < mask) { minimal = false; break; }
                    }
                    if (!minimal) continue;
                    std::vector<int> ovf(p);
                    for (int t = 0; t < p; ++t) ovf[t] = (mask >> t) & 1;
                    jobs.push_back({cyc[0], p, ovf});
                }
            }
        }
        std::atomic<size_t> j_idx{0};
        std::atomic<int> ex_cnt{0}, op_cnt{0}, hit_cnt{0};
        std::mutex mtx;
        unsigned nth = std::max(1u, std::thread::hardware_concurrency());
        auto w10 = [&]() {
            while (true) {
                size_t i = j_idx.fetch_add(1);
                if (i >= jobs.size()) return;
                SingleWireAutomaton swa;
                swa.b = 10; swa.p = jobs[i].p; swa.w0 = jobs[i].w0; swa.ovf = jobs[i].ovf;
                if (swa.solve(arena_b10, 100000)) {
                    hit_cnt.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "[BASE 10 PROVED!!] X(k) = " << fmt_vec(swa.sol_P0, 10)
                              << " (" << swa.w0 << ")^k " << fmt_vec(swa.sol_S0, 10)
                              << " (p=" << swa.p << ", delta=" << swa.delta << ")\n" << std::flush;
                } else if (swa.exhausted_all_m) ex_cnt.fetch_add(1);
                else op_cnt.fetch_add(1);
            }
        };
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nth; ++t) pool.emplace_back(w10);
        for (auto& th : pool) th.join();
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[BASE 10 SINGLE-WIRE ({3,6} & {5,1,2,4,8,7} ALL p<=" << max_p_b10 << ")] Sigs=" << jobs.size()
                  << " | Exhausted(all m<inf)=" << ex_cnt.load()
                  << " | Hits=" << hit_cnt.load()
                  << " | Open=" << op_cnt.load()
                  << " | " << std::fixed << std::setprecision(1) << ms << " ms\n\n" << std::flush;
    }

    // 3. Multi-Base Single-Wire Sweep across b = 3..36 (p <= 8)!
    std::vector<int> bases;
    for (int b = 3; b <= 36; ++b) if (b != 4 && b != 10) bases.push_back(b);
    std::atomic<size_t> b_idx{0};
    std::mutex pmtx;
    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    auto wb = [&]() {
        while (true) {
            size_t i = b_idx.fetch_add(1);
            if (i >= bases.size()) return;
            int b = bases[i];
            auto rep = search_single_wire_base(b, 8, 400000ULL);
            std::lock_guard<std::mutex> lk(pmtx);
            if (rep.proved) {
                std::cout << "[SINGLE-WIRE PROVED!!] Base " << std::setw(2) << b
                          << " | p=" << rep.p << " (k->k+" << rep.delta << ", k>=" << rep.k0 << ")"
                          << " | w0=" << dchar(rep.w0) << ", m=" << rep.m
                          << " | " << std::fixed << std::setprecision(1) << rep.ms << " ms\n"
                          << "                       X(k) = " << fmt_vec(rep.P0, b)
                          << " (" << dchar(rep.w0) << ")^k " << fmt_vec(rep.S0, b) << "\n" << std::flush;
            } else if (rep.total_sigs > 0) {
                std::cout << "[single-wire no-go] Base " << std::setw(2) << b
                          << " | Sigs=" << rep.total_sigs
                          << " (exhausted=" << rep.exhausted_sigs << ", open=" << rep.open_sigs << ")"
                          << " | " << std::fixed << std::setprecision(1) << rep.ms << " ms\n" << std::flush;
            }
        }
    };
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nth; ++t) pool.emplace_back(wb);
    for (auto& th : pool) th.join();
    return 0;
}
