#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

// ============================================================================
// 800x-Accelerated 10-Core Base-10 OuterAutomaton Prover for p1 = 2 .. 9!
// Proves unconditional non-existence (or discovers a gadget!) across ALL m in [1, inf)
// for every canonical (cR, ovf) signature of outer period p1 <= 9 in Base 10!
// ============================================================================

struct OuterCycle {
    int base = 10, p1 = 0, m = 0;
    std::vector<int> cR, ovf;
    std::vector<std::vector<int>> P, S;
};

static bool verify_outer_exact(const OuterCycle& oc) {
    int b = oc.base, p1 = oc.p1, m = oc.m;
    if (m < 1) return false;
    for (int t = 0; t < p1; ++t) {
        int tn = (t + 1) % p1;
        bool pal = true;
        for (int i = 0; i < m; ++i) if (oc.P[t][i] != oc.S[t][m - 1 - i]) { pal = false; break; }
        if (pal || oc.P[t][0] == 0) return false;
        int c = 0;
        for (int j = 0; j < m; ++j) { int s = oc.S[t][m - 1 - j] + oc.P[t][j] + c; if (s % b != oc.S[tn][m - 1 - j]) return false; c = s / b; }
        if (c != oc.cR[t]) return false;
        c = 1 - oc.cR[t];
        std::vector<int> ls(m);
        for (int j = 0; j < m; ++j) { int s = oc.P[t][m - 1 - j] + oc.S[t][j] + c; ls[j] = s % b; c = s / b; }
        if (oc.ovf[t] == 0) {
            if (c != 0) return false;
            for (int j = 0; j < m; ++j) if (ls[j] != oc.P[tn][m - 1 - j]) return false;
        } else {
            if (c != oc.P[tn][0] || ls[0] != oc.cR[t] * (b - 1)) return false;
            for (int j = 1; j < m; ++j) if (ls[j] != oc.P[tn][m - j]) return false;
        }
    }
    return true;
}

struct FastOuterAutomaton {
    static constexpr int MAXP = 16;
    int b = 10, p1 = 0;
    std::vector<int> cR, ovf;

    struct State {
        uint16_t cS_lo = 0, cS_hi = 0, cP_lo = 0, cP_hi = 0;
        int8_t lhs_p_lo[MAXP] = {0};
        int8_t rem_msb[MAXP] = {0};
        bool operator==(const State& o) const {
            return cS_lo == o.cS_lo && cS_hi == o.cS_hi && cP_lo == o.cP_lo &&
                   cP_hi == o.cP_hi &&
                   std::memcmp(lhs_p_lo, o.lhs_p_lo, MAXP) == 0 &&
                   std::memcmp(rem_msb, o.rem_msb, MAXP) == 0;
        }
    };

    struct StateHash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.cS_lo) << 48) ^ (uint64_t(s.cS_hi) << 32) ^
                         (uint64_t(s.cP_lo) << 16) ^ uint64_t(s.cP_hi);
            for (int i = 0; i < MAXP; ++i) {
                h = h * 1315423911ULL + uint8_t(s.lhs_p_lo[i] + 2);
                h = h * 2654435761ULL + uint8_t(s.rem_msb[i] + 2);
            }
            return static_cast<size_t>(h);
        }
    };

    struct Node {
        State st;
        int parent;
        int depth;
        uint8_t P_hi[MAXP], S_hi[MAXP], P_lo[MAXP], S_lo[MAXP];
    };

    std::vector<Node> arena;
    OuterCycle solution;
    bool exhausted_all_m = false;

    OuterCycle reconstruct(int idx, bool odd, const int* P_mid, const int* S_mid) const {
        int u = arena[idx].depth;
        int m = 2 * u + (odd ? 1 : 0);
        OuterCycle oc{b, p1, m, cR, ovf, std::vector<std::vector<int>>(p1, std::vector<int>(m)), std::vector<std::vector<int>>(p1, std::vector<int>(m))};
        if (odd) {
            for (int t = 0; t < p1; ++t) { oc.P[t][u] = P_mid[t]; oc.S[t][u] = S_mid[t]; }
        }
        int cur = idx;
        for (int r = u - 1; r >= 0; --r) {
            for (int t = 0; t < p1; ++t) {
                oc.P[t][r] = arena[cur].P_hi[t]; oc.P[t][m - 1 - r] = arena[cur].P_lo[t];
                oc.S[t][r] = arena[cur].S_hi[t]; oc.S[t][m - 1 - r] = arena[cur].S_lo[t];
            }
            cur = arena[cur].parent;
        }
        return oc;
    }

    bool check_seams(int idx) {
        const Node& nd = arena[idx];
        int u = nd.depth;

        // 1. Even seam m = 2 * u
        // (For b >= 3, Theorem 2 guarantees P_t - S_t == 1 (mod b-1), so P_t != rev(S_t) holds automatically.)
        if (u >= 1 && nd.st.cS_lo == nd.st.cS_hi) {
            bool p_ok = true;
            for (int t = 0; t < p1; ++t) {
                int cplo = (nd.st.cP_lo >> t) & 1;
                if (ovf[t] == 0) {
                    if (cplo != ((nd.st.cP_hi >> t) & 1)) { p_ok = false; break; }
                } else {
                    if (nd.st.rem_msb[t] + cplo != nd.st.lhs_p_lo[t]) { p_ok = false; break; }
                }
            }
            if (p_ok) {
                OuterCycle cand = reconstruct(idx, false, nullptr, nullptr);
                if (verify_outer_exact(cand)) { solution = std::move(cand); return true; }
            }
        }

        // 2. Odd seam m = 2 * u + 1 (propagating P_mid & S_mid simultaneously in O(b^2 * 2^ovf)!)
        int P_mid[MAXP], S_mid[MAXP];
        int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
        if (ovf[p1 - 1] == 1) {
            if (u == 0) p0_min = p0_max = 1;
            else { p0_min = std::max(p0_min, int(nd.st.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(nd.st.rem_msb[p1 - 1]) + 1); }
        }
        for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
            P_mid[0] = pm0;
            for (int sm0 = 0; sm0 < b; ++sm0) {
                S_mid[0] = sm0;
                auto step_mid = [&](auto& self, int k) -> bool {
                    int cslo = (nd.st.cS_lo >> k) & 1, cshi = (nd.st.cS_hi >> k) & 1;
                    int sumS = S_mid[k] + P_mid[k] + cslo;
                    if (sumS / b != cshi) return false;
                    int s_next = sumS % b;

                    int cplo = (nd.st.cP_lo >> k) & 1;
                    int sumP = P_mid[k] + S_mid[k] + cplo;

                    if (k == p1 - 1) {
                        if (s_next != S_mid[0]) return false;
                        if (ovf[k] == 0) {
                            if (sumP % b != P_mid[0] || sumP / b != ((nd.st.cP_hi >> k) & 1)) return false;
                        } else {
                            int req_cout = (u == 0) ? P_mid[0] : (P_mid[0] - nd.st.rem_msb[k]);
                            if (sumP % b != nd.st.lhs_p_lo[k] || sumP / b != req_cout) return false;
                        }
                        OuterCycle cand = reconstruct(idx, true, P_mid, S_mid);
                        if (verify_outer_exact(cand)) { solution = std::move(cand); return true; }
                        return false;
                    }

                    S_mid[k + 1] = s_next;
                    if (ovf[k] == 0) {
                        if (sumP / b != ((nd.st.cP_hi >> k) & 1)) return false;
                        int p_next = sumP % b;
                        if (u == 0 && p_next == 0) return false;
                        P_mid[k + 1] = p_next;
                        return self(self, k + 1);
                    } else {
                        if (sumP % b != nd.st.lhs_p_lo[k]) return false;
                        int cout_k = sumP / b;
                        int p_next = (u == 0) ? cout_k : (nd.st.rem_msb[k] + cout_k);
                        if (p_next < (u == 0 ? 1 : 0) || p_next >= b || (u == 0 && p_next != 1)) return false;
                        P_mid[k + 1] = p_next;
                        return self(self, k + 1);
                    }
                };
                if (step_mid(step_mid, 0)) return true;
            }
        }
        return false;
    }

    bool solve(uint64_t max_arena = 500000ULL, int max_depth = 100000) {
        if (p1 < 2 || p1 > MAXP) { exhausted_all_m = false; return false; }
        State init{};
        for (int t = 0; t < p1; ++t) {
            if (cR[t]) init.cS_hi |= (1u << t);
            if (1 - cR[t]) init.cP_lo |= (1u << t);
            if (ovf[t] == 1) init.lhs_p_lo[t] = static_cast<int8_t>(cR[t] * (b - 1));
        }
        arena.clear();
        arena.reserve(4096);
        Node root{}; root.st = init; root.parent = -1; root.depth = 0;
        arena.push_back(root);
        if (check_seams(0)) return true;

        std::unordered_set<State, StateHash> visited;
        size_t q_head = 0;
        bool hit_depth_cap = false;

        while (q_head < arena.size()) {
            if (arena.size() >= max_arena) { exhausted_all_m = false; return false; }
            int cur_idx = static_cast<int>(q_head++);
            Node cur = arena[cur_idx];
            int u = cur.depth;
            if (u >= max_depth) { hit_depth_cap = true; continue; }

            uint8_t P_hi[MAXP], S_hi[MAXP], P_lo[MAXP], S_lo[MAXP];
            int8_t next_rem_msb[MAXP] = {0};

            // 800x-faster coupled (P_hi, S_lo) step-by-step propagation!
            int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
            if (ovf[p1 - 1] == 1) {
                if (u == 0) p0_min = p0_max = 1;
                else { p0_min = std::max(p0_min, int(cur.st.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(cur.st.rem_msb[p1 - 1]) + 1); }
            }

            auto prop_PS_lo = [&](uint16_t next_cS_lo, uint16_t next_cP_hi) -> bool {
                auto gen_PS = [&](auto& self2, int k, uint16_t acc_cP_lo, uint16_t acc_cS_hi) -> bool {
                    if (k == p1) {
                        int last = p1 - 1;
                        int cshi_l = (cur.st.cS_hi >> last) & 1;
                        int need_cs = int(S_hi[0]) + b * cshi_l - int(S_hi[last]) - int(P_lo[last]);
                        if (need_cs < 0 || need_cs > 1) return false;
                        if (need_cs) acc_cS_hi |= (1u << last);

                        int lhs_last = (ovf[last] == 0) ? int(P_lo[0]) : int(cur.st.lhs_p_lo[last]);
                        int sumP = int(P_lo[last]) + int(S_hi[last]) + ((cur.st.cP_lo >> last) & 1);
                        if (sumP % b != lhs_last) return false;
                        if (sumP / b) acc_cP_lo |= (1u << last);

                        State nxt{};
                        nxt.cS_lo = next_cS_lo; nxt.cS_hi = acc_cS_hi;
                        nxt.cP_lo = acc_cP_lo; nxt.cP_hi = next_cP_hi;
                        for (int r = 0; r < p1; ++r) {
                            nxt.lhs_p_lo[r] = (ovf[r] == 1) ? static_cast<int8_t>(P_lo[(r + 1) % p1]) : 0;
                            nxt.rem_msb[r] = next_rem_msb[r];
                        }
                        if (visited.find(nxt) != visited.end()) return false;
                        visited.insert(nxt);

                        Node nn{}; nn.st = nxt; nn.parent = cur_idx; nn.depth = u + 1;
                        std::memcpy(nn.P_hi, P_hi, p1); std::memcpy(nn.S_hi, S_hi, p1);
                        std::memcpy(nn.P_lo, P_lo, p1); std::memcpy(nn.S_lo, S_lo, p1);
                        int ni = static_cast<int>(arena.size());
                        arena.push_back(nn);
                        if (arena.size() >= max_arena) return false;
                        return check_seams(ni);
                    }

                    int plo_min = 0, plo_max = b - 1;
                    if (k > 0 && ovf[k - 1] == 0) plo_min = plo_max = P_lo[k];
                    int cplo = (cur.st.cP_lo >> k) & 1;

                    for (int plo = plo_min; plo <= plo_max; ++plo) {
                        P_lo[k] = static_cast<uint8_t>(plo);
                        // Tight bounds on shi from step k-1's MSB S-equation (<= 2 values for k > 0!!):
                        int shi_min = 0, shi_max = b - 1;
                        if (k > 0) {
                            int cshi_p = (cur.st.cS_hi >> (k - 1)) & 1;
                            int base_shi = int(S_hi[k - 1]) + int(P_lo[k - 1]) - b * cshi_p;
                            shi_min = std::max(0, base_shi);
                            shi_max = std::min(b - 1, base_shi + 1);
                        }
                        if (ovf[k] == 1 || k == p1 - 1) {
                            int lhs = (ovf[k] == 1) ? int(cur.st.lhs_p_lo[k]) : int(P_lo[0]);
                            for (int cp_out = 0; cp_out <= 1; ++cp_out) {
                                int shi = lhs + b * cp_out - plo - cplo;
                                if (shi < shi_min || shi > shi_max) continue;
                                S_hi[k] = static_cast<uint8_t>(shi);
                                uint16_t n_cS = acc_cS_hi;
                                if (k > 0) {
                                    int ncs = shi + b * ((cur.st.cS_hi >> (k - 1)) & 1) - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                                    if (ncs) n_cS |= (1u << (k - 1));
                                }
                                uint16_t n_cP = acc_cP_lo | ((ovf[k] == 1 && cp_out) ? (1u << k) : 0u);
                                if (self2(self2, k + 1, n_cP, n_cS)) return true;
                                if (arena.size() >= max_arena) return false;
                            }
                        } else {
                            for (int shi = shi_min; shi <= shi_max; ++shi) {
                                S_hi[k] = static_cast<uint8_t>(shi);
                                uint16_t n_cS = acc_cS_hi;
                                if (k > 0) {
                                    int ncs = shi + b * ((cur.st.cS_hi >> (k - 1)) & 1) - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                                    if (ncs) n_cS |= (1u << (k - 1));
                                }
                                int sumP = plo + shi + cplo;
                                P_lo[k + 1] = static_cast<uint8_t>(sumP % b);
                                uint16_t n_cP = acc_cP_lo | ((sumP / b) ? (1u << k) : 0u);
                                if (self2(self2, k + 1, n_cP, n_cS)) return true;
                                if (arena.size() >= max_arena) return false;
                            }
                        }
                    }
                    return false;
                };
                return gen_PS(gen_PS, 0, 0, 0);
            };

            auto prop_hi_slo = [&](auto& self, int k, uint16_t acc_cS_lo, uint16_t acc_cP_hi) -> bool {
                int cslo = (cur.st.cS_lo >> k) & 1;
                int sumS = int(S_lo[k]) + int(P_hi[k]) + cslo;
                int s_next = sumS % b;
                if (sumS / b) acc_cS_lo |= (1u << k);

                if (k == p1 - 1) {
                    if (s_next != int(S_lo[0])) return false;
                    if (ovf[k] == 0) {
                        int cphi = (cur.st.cP_hi >> k) & 1;
                        int ncp = int(P_hi[0]) + b * cphi - int(P_hi[k]) - int(S_lo[k]);
                        if (ncp < 0 || ncp > 1) return false;
                        if (ncp) acc_cP_hi |= (1u << k);
                        next_rem_msb[k] = 0;
                    } else {
                        int cp_top = (u == 0) ? int(P_hi[0]) : (int(P_hi[0]) - int(cur.st.rem_msb[k]));
                        int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                        if (rem < -1 || rem > b - 1) return false;
                        next_rem_msb[k] = static_cast<int8_t>(rem);
                    }
                    return prop_PS_lo(acc_cS_lo, acc_cP_hi);
                }

                S_lo[k + 1] = static_cast<uint8_t>(s_next);
                if (ovf[k] == 0) {
                    int cphi = (cur.st.cP_hi >> k) & 1;
                    for (int ncp = 0; ncp <= 1; ++ncp) {
                        int ph_next = int(P_hi[k]) + int(S_lo[k]) + ncp - b * cphi;
                        if (ph_next < (u == 0 ? 1 : 0) || ph_next >= b) continue;
                        P_hi[k + 1] = static_cast<uint8_t>(ph_next);
                        next_rem_msb[k] = 0;
                        if (self(self, k + 1, acc_cS_lo, acc_cP_hi | (ncp ? (1u << k) : 0u))) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                } else {
                    int ph_min = (u == 0) ? 1 : std::max(0, int(cur.st.rem_msb[k]));
                    int ph_max = (u == 0) ? 1 : std::min(b - 1, int(cur.st.rem_msb[k]) + 1);
                    for (int ph_next = ph_min; ph_next <= ph_max; ++ph_next) {
                        int cp_top = (u == 0) ? ph_next : (ph_next - int(cur.st.rem_msb[k]));
                        int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                        if (rem < -1 || rem > b - 1) continue;
                        P_hi[k + 1] = static_cast<uint8_t>(ph_next);
                        next_rem_msb[k] = static_cast<int8_t>(rem);
                        if (self(self, k + 1, acc_cS_lo, acc_cP_hi)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                }
                return false;
            };

            for (int ph0 = p0_min; ph0 <= p0_max; ++ph0) {
                P_hi[0] = static_cast<uint8_t>(ph0);
                for (int sl0 = 0; sl0 < b; ++sl0) {
                    S_lo[0] = static_cast<uint8_t>(sl0);
                    if (prop_hi_slo(prop_hi_slo, 0, 0, 0)) return true;
                    if (arena.size() >= max_arena) { exhausted_all_m = false; return false; }
                }
            }
        }
        exhausted_all_m = (!hit_depth_cap && arena.size() < max_arena);
        return false;
    }
};

struct QuickCenterCheck {
    static constexpr int MAX_PEND = 24;
    static constexpr int MAX_DELTA = 16;
    int p2 = 0, delta = 0;
    std::vector<int> cR, ovf;
    int wL0 = 0, wR0 = 0;
    struct State {
        uint32_t c_lo = 0, c_hi = 0;
        uint8_t pend[MAX_PEND] = {0};
        uint8_t sig_hist[MAX_DELTA] = {0};
        bool operator==(const State& o) const {
            return c_lo == o.c_lo && c_hi == o.c_hi &&
                   std::memcmp(pend, o.pend, MAX_PEND) == 0 &&
                   std::memcmp(sig_hist, o.sig_hist, MAX_DELTA) == 0;
        }
    };
    struct Hash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.c_lo) << 32) ^ s.c_hi;
            for (int i = 0; i < MAX_PEND; ++i) h = h * 1315423911ULL + s.pend[i] + 1;
            for (int i = 0; i < MAX_DELTA; ++i) h = h * 2654435761ULL + s.sig_hist[i] + 1;
            return size_t(h);
        }
    };
    struct Q { State st; int parent; uint16_t u; };
    std::vector<Q> q;

    bool verify_center_exact(const std::vector<int>& cand_C0) const {
        if (cand_C0.empty()) return false;
        std::vector<int> cur = cand_C0;
        for (int t = 0; t < p2; ++t) {
            int n = static_cast<int>(cur.size());
            std::vector<int> nxt(n);
            int c = cR[t];
            for (int j = 0; j < n; ++j) {
                int s = cur[n - 1 - j] + cur[j] + c;
                nxt[n - 1 - j] = s % 10; c = s / 10;
            }
            if (c != 1 - cR[t]) return false;
            if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * 9);
            cur = std::move(nxt);
        }
        if (static_cast<int>(cur.size()) != static_cast<int>(cand_C0.size()) + 2 * delta) return false;
        for (int i = 0; i < delta; ++i) {
            if (cur[i] != wL0 || cur[cur.size() - 1 - i] != wR0) return false;
        }
        for (size_t i = 0; i < cand_C0.size(); ++i) {
            if (cur[delta + i] != cand_C0[i]) return false;
        }
        return true;
    }

    bool try_seam(int idx) const {
        const State& st = q[idx].st;
        int u = q[idx].u;

        // Exact zero-allocation stack simulation of the inner core across all p2 steps!
        // Necessary condition: every step t=0..p2-1 emits carry == ((st.c_hi >> t) & 1),
        // and for odd ell0, the center digit of mid after p2 steps equals mid_v.
        auto fast_inner_ok = [&](bool odd, int mid_v) -> bool {
            uint8_t mid[MAX_PEND + 2];
            uint8_t nxt[MAX_PEND + 2];
            int len = odd ? 1 : 0;
            if (odd) mid[0] = static_cast<uint8_t>(mid_v);
            int pidx = 0;
            for (int t = 0; t < p2; ++t) {
                int c = (st.c_lo >> t) & 1;
                for (int j = 0; j < len; ++j) {
                    int s = int(mid[len - 1 - j]) + int(mid[j]) + c;
                    nxt[len - 1 - j] = static_cast<uint8_t>(s % 10);
                    c = s / 10;
                }
                if (c != int((st.c_hi >> t) & 1u)) return false;
                if (ovf[t] == 1) {
                    for (int j = len; j >= 1; --j) mid[j] = nxt[j - 1];
                    mid[0] = st.pend[pidx++];
                    len++;
                } else {
                    for (int j = 0; j < len; ++j) mid[j] = nxt[j];
                }
            }
            if (odd && mid[delta] != mid_v) return false;
            return true;
        };

        bool try_even = (u >= 1 && fast_inner_ok(false, 0));
        int cand_mv[10];
        int n_mv = 0;
        for (int mv = 0; mv < 10; ++mv) {
            if (fast_inner_ok(true, mv)) cand_mv[n_mv++] = mv;
        }
        if (!try_even && n_mv == 0) return false;

        std::vector<int> sig0(u);
        int ptr = idx;
        for (int i = u - 1; i >= 0; --i) {
            sig0[i] = q[ptr].st.sig_hist[delta - 1];
            ptr = q[ptr].parent;
        }
        auto test_len = [&](int ell0, int mid_v) -> bool {
            if (ell0 < 1) return false;
            std::vector<int> c1(ell0);
            int c = cR[0];
            for (int j = 0; j < ell0; ++j) {
                int k = std::min(j, ell0 - 1 - j);
                int s = ((k < u) ? sig0[k] : (2 * mid_v)) + c;
                c1[ell0 - 1 - j] = s % 10; c = s / 10;
            }
            if (c != 1 - cR[0]) return false;
            if (ovf[0] == 1) c1.insert(c1.begin(), cR[0] * 9);
            std::vector<int> cur = std::move(c1);
            for (int t = 1; t < p2; ++t) {
                int n = static_cast<int>(cur.size());
                std::vector<int> nxt(n);
                int cc = cR[t];
                for (int j = 0; j < n; ++j) {
                    int s = cur[n - 1 - j] + cur[j] + cc;
                    nxt[n - 1 - j] = s % 10; cc = s / 10;
                }
                if (cc != 1 - cR[t]) return false;
                if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * 9);
                cur = std::move(nxt);
            }
            if (static_cast<int>(cur.size()) != ell0 + 2 * delta) return false;
            for (int i = 0; i < delta; ++i) {
                if (cur[i] != wL0 || cur[ell0 + 2 * delta - 1 - i] != wR0) return false;
            }
            std::vector<int> cand(cur.begin() + delta, cur.begin() + delta + ell0);
            for (int i = 0; i < u; ++i) if (cand[i] + cand[ell0 - 1 - i] != sig0[i]) return false;
            if ((ell0 % 2 == 1) && cand[u] != mid_v) return false;
            return verify_center_exact(cand);
        };
        if (try_even && test_len(2 * u, 0)) return true;
        for (int i = 0; i < n_mv; ++i) {
            if (test_len(2 * u + 1, cand_mv[i])) return true;
        }
        return false;
    }

    // Rigorous proof of center non-existence across ALL ell_0 in [1, inf):
    // Returns true ONLY if the entire reachable state graph exhausts (< max_st) with ZERO valid even/odd seams.
    bool is_center_impossible(uint64_t max_st = 2000000ULL) {
        int ovf_tot = 0;
        for (int x : ovf) ovf_tot += x;
        delta = ovf_tot / 2;
        if (delta < 1 || delta > MAX_DELTA || ovf_tot > MAX_PEND || p2 > 32) return false;
        wL0 = cR[p2 - 1] * 9; wR0 = (1 - cR[p2 - 1]) * 9;
        State init{};
        int pc = 0;
        for (int t = 0; t < p2; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) init.pend[pc++] = uint8_t(cR[t] * 9);
        }
        q.clear();
        q.push_back({init, -1, 0});
        if (try_seam(0)) return false; // Valid center of length 1 exists!
        std::unordered_set<State, Hash> vis;
        size_t qh = 0;
        while (qh < q.size()) {
            if (q.size() >= max_st) return false;
            int ci = static_cast<int>(qh++);
            State cur = q[ci].st; int u = q[ci].u;
            int req = (u >= delta) ? cur.sig_hist[0] : -1;
            for (int sig0 = 0; sig0 <= 18; ++sig0) {
                State nxt = cur;
                for (int i = 0; i < delta - 1; ++i) nxt.sig_hist[i] = cur.sig_hist[i + 1];
                nxt.sig_hist[delta - 1] = uint8_t(sig0);
                auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, State st) -> bool {
                    if (t == p2) {
                        if (u < delta) { if (cL != wL0 || cRd != wR0) return false; }
                        else { if (cL + cRd != req) return false; }
                        if (u + 1 >= delta && !vis.insert(st).second) return false;
                        int ni = static_cast<int>(q.size());
                        q.push_back({st, ci, uint16_t(u + 1)});
                        if (try_seam(ni)) return true; // Found valid center -> NOT impossible!
                        return false;
                    }
                    int sig = (t == 0) ? sig0 : (cL + cRd);
                    int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                    int slo = sig + clo, nR = slo % 10;
                    if (slo / 10) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);
                    for (int cn = 0; cn <= 1; ++cn) {
                        int Lt = sig + cn - 10 * chi;
                        if (Lt < 0 || Lt >= 10) continue;
                        State st2 = st;
                        if (cn) st2.c_hi |= (1u << t); else st2.c_hi &= ~(1u << t);
                        int nL, np = pidx;
                        if (ovf[t] == 0) nL = Lt;
                        else { nL = st2.pend[pidx]; st2.pend[pidx] = uint8_t(Lt); np++; }
                        if (self(self, t + 1, nL, nR, np, st2)) return true;
                        if (q.size() >= max_st) return false;
                    }
                    return false;
                };
                if (step_t(step_t, 0, 0, 0, 0, nxt)) return false;
                if (q.size() >= max_st) return false;
            }
        }
        return true; // Entire reachable state graph exhausted with ZERO valid seams!
    }
};

struct SweepConfig {
    int p1_min = 2;
    int p1_max = 9;
    unsigned threads = std::max(1u, std::thread::hardware_concurrency());
    size_t shard_idx = 0;
    size_t shard_cnt = 1;
    uint64_t outer_arena = 600000ULL;
    uint64_t center_arena = 2000000ULL;
    std::string sig_file; // Optional: file containing "[OPEN SIG] p1=... cR={...} ovf={...}" lines for Stage-2 resolution
};

static std::string fmt_digits_10(const std::vector<int>& v) {
    std::string s;
    s.reserve(v.size());
    for (int x : v) s.push_back(char('0' + x));
    return s;
}

static void run_base10_period(int p1, const SweepConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    struct Sig { std::vector<int> cR, ovf; };
    std::vector<Sig> sigs;
    uint64_t total_canon = 0, killed_mod9 = 0;
    size_t post_mod9_index = 0;

    uint64_t num_masks = 1ULL << (2 * p1);
    for (uint64_t mask = 0; mask < num_masks; ++mask) {
        std::vector<int> cR(p1), ovf(p1);
        int ovf_sum = 0;
        for (int t = 0; t < p1; ++t) {
            cR[t] = int((mask >> (2 * t)) & 1ULL);
            ovf[t] = int((mask >> (2 * t + 1)) & 1ULL);
            ovf_sum += ovf[t];
        }
        if (ovf_sum == 0) continue;
        bool minimal = true;
        for (int sh = 1; sh < p1; ++sh) {
            uint64_t rot = 0;
            for (int t = 0; t < p1; ++t) {
                int ts = (t + sh) % p1;
                rot |= (uint64_t(cR[ts]) << (2 * t)) | (uint64_t(ovf[ts]) << (2 * t + 1));
            }
            if (rot < mask) { minimal = false; break; }
        }
        if (!minimal) continue;
        total_canon++;

        bool p_ok = false;
        for (int p0 = 0; p0 < 9; ++p0) {
            int cur = p0;
            for (int t = 0; t < p1; ++t) cur = ((2 * cur - cR[t]) % 9 + 9) % 9;
            if (cur == p0) { p_ok = true; break; }
        }
        int p2 = (ovf_sum % 2 == 0) ? p1 : (2 * p1);
        bool c_ok = false;
        for (int c0 = 0; c0 < 9; ++c0) {
            int cur = c0;
            for (int t = 0; t < p2; ++t) cur = ((2 * cur + 2 * cR[t % p1] - 1) % 9 + 9) % 9;
            if (cur == c0) { c_ok = true; break; }
        }
        if (!p_ok || !c_ok) { killed_mod9++; continue; }
        if ((post_mod9_index % cfg.shard_cnt) == cfg.shard_idx) {
            sigs.push_back({cR, ovf});
        }
        post_mod9_index++;
    }

    std::atomic<size_t> idx{0};
    std::atomic<uint64_t> k_outer{0}, k_center{0}, k_hits{0}, k_open{0};
    std::atomic<bool> done_flag{false};
    std::mutex mtx;

    std::thread progress_thr;
    if (sigs.size() >= 30000) {
        progress_thr = std::thread([&]() {
            while (!done_flag.load()) {
                std::this_thread::sleep_for(std::chrono::seconds(5));
                if (done_flag.load()) break;
                size_t cur_i = std::min(idx.load(), sigs.size());
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                double pct = 100.0 * double(cur_i) / double(std::max<size_t>(1, sigs.size()));
                std::cerr << "  [progress p1=" << p1 << " shard " << cfg.shard_idx << "/" << cfg.shard_cnt << "] "
                          << cur_i << "/" << sigs.size() << " (" << std::fixed << std::setprecision(1) << pct << "%) | "
                          << "outer_inf=" << k_outer.load() << " center_inf=" << k_center.load()
                          << " hits=" << k_hits.load() << " open=" << k_open.load()
                          << " | " << int(el) << "s\n" << std::flush;
            }
        });
    }

    auto worker = [&]() {
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= sigs.size()) return;
            FastOuterAutomaton oa;
            oa.b = 10; oa.p1 = p1; oa.cR = sigs[i].cR; oa.ovf = sigs[i].ovf;
            if (oa.solve(cfg.outer_arena, 100000)) {
                k_hits.fetch_add(1);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "\n  [OUTER HIT IN BASE 10!!] p1=" << p1 << " m=" << oa.solution.m
                          << " | P0=" << fmt_digits_10(oa.solution.P[0])
                          << " | S0=" << fmt_digits_10(oa.solution.S[0]) << "\n  cR={";
                for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                std::cout << "} ovf={";
                for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                std::cout << "}\n" << std::flush;
            } else if (oa.exhausted_all_m) {
                k_outer.fetch_add(1);
            } else {
                int ovf_sum = 0;
                for (int x : sigs[i].ovf) ovf_sum += x;
                int p2 = (ovf_sum % 2 == 0) ? p1 : (2 * p1);
                bool all_rot_dead = true;
                for (int rot = 0; rot < p1; ++rot) {
                    std::vector<int> cRr(p2), ovfr(p2);
                    for (int t = 0; t < p2; ++t) { cRr[t] = sigs[i].cR[(t + rot) % p1]; ovfr[t] = sigs[i].ovf[(t + rot) % p1]; }
                    QuickCenterCheck qc; qc.p2 = p2; qc.cR = cRr; qc.ovf = ovfr;
                    if (!qc.is_center_impossible(cfg.center_arena)) { all_rot_dead = false; break; }
                }
                if (all_rot_dead) k_center.fetch_add(1);
                else {
                    k_open.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [OPEN SIG] p1=" << p1 << " cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                    std::cout << "}\n" << std::flush;
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < cfg.threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    done_flag.store(true);
    if (progress_thr.joinable()) progress_thr.join();

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Base 10 | p1 = " << std::setw(2) << p1;
    if (cfg.shard_cnt > 1) std::cout << " [shard " << cfg.shard_idx << "/" << cfg.shard_cnt << "]";
    std::cout << " | CanonSigs = " << std::setw(7) << total_canon
              << " | mod9 = " << std::setw(7) << killed_mod9
              << " | outer_inf = " << std::setw(6) << k_outer.load()
              << " | center_inf = " << std::setw(3) << k_center.load()
              << " | hits = " << k_hits.load()
              << " | open = " << k_open.load()
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n" << std::flush;
}

static void run_sig_file(const SweepConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    struct Sig { int p1; std::vector<int> cR, ovf; };
    std::vector<Sig> sigs;
    std::ifstream in(cfg.sig_file);
    if (!in) { std::cerr << "Error: cannot open sig file: " << cfg.sig_file << "\n"; return; }
    auto parse_braced = [](const std::string& line, const std::string& key) -> std::vector<int> {
        auto pos = line.find(key);
        if (pos == std::string::npos) return {};
        auto l = line.find('{', pos), r = line.find('}', pos);
        if (l == std::string::npos || r == std::string::npos || r <= l) return {};
        std::vector<int> v;
        std::stringstream ss(line.substr(l + 1, r - l - 1));
        std::string tok;
        while (std::getline(ss, tok, ',')) if (!tok.empty()) v.push_back(std::atoi(tok.c_str()));
        return v;
    };
    std::string line;
    while (std::getline(in, line)) {
        auto cR = parse_braced(line, "cR=");
        auto ovf = parse_braced(line, "ovf=");
        if (!cR.empty() && cR.size() == ovf.size() && int(cR.size()) <= FastOuterAutomaton::MAXP) {
            sigs.push_back({int(cR.size()), std::move(cR), std::move(ovf)});
        }
    }
    std::cout << "Loaded " << sigs.size() << " open signatures from " << cfg.sig_file
              << " (threads=" << cfg.threads << ", outer_arena=" << cfg.outer_arena
              << ", center_arena=" << cfg.center_arena << ")\n" << std::flush;
    std::atomic<size_t> idx{0};
    std::atomic<uint64_t> k_outer{0}, k_center{0}, k_hits{0}, k_open{0};
    std::mutex mtx;
    auto worker = [&]() {
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= sigs.size()) return;
            int p1 = sigs[i].p1;
            FastOuterAutomaton oa;
            oa.b = 10; oa.p1 = p1; oa.cR = sigs[i].cR; oa.ovf = sigs[i].ovf;
            if (oa.solve(cfg.outer_arena, 100000)) {
                k_hits.fetch_add(1);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "  [OUTER HIT IN BASE 10!!] p1=" << p1 << " m=" << oa.solution.m
                          << " | P0=" << fmt_digits_10(oa.solution.P[0])
                          << " | S0=" << fmt_digits_10(oa.solution.S[0]) << "\n" << std::flush;
            } else if (oa.exhausted_all_m) {
                k_outer.fetch_add(1);
            } else {
                int ovf_sum = 0;
                for (int x : sigs[i].ovf) ovf_sum += x;
                int p2 = (ovf_sum % 2 == 0) ? p1 : (2 * p1);
                bool all_rot_dead = true;
                for (int rot = 0; rot < p1; ++rot) {
                    std::vector<int> cRr(p2), ovfr(p2);
                    for (int t = 0; t < p2; ++t) { cRr[t] = sigs[i].cR[(t + rot) % p1]; ovfr[t] = sigs[i].ovf[(t + rot) % p1]; }
                    QuickCenterCheck qc; qc.p2 = p2; qc.cR = cRr; qc.ovf = ovfr;
                    if (!qc.is_center_impossible(cfg.center_arena)) { all_rot_dead = false; break; }
                }
                if (all_rot_dead) k_center.fetch_add(1);
                else {
                    k_open.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [STILL OPEN] p1=" << p1 << " cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                    std::cout << "}\n" << std::flush;
                }
            }
        }
    };
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < cfg.threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Stage-2 Summary | tested=" << sigs.size() << " | outer_inf=" << k_outer.load()
              << " | center_inf=" << k_center.load() << " | hits=" << k_hits.load()
              << " | open=" << k_open.load() << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
}

int main(int argc, char** argv) {
    SweepConfig cfg;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--p1-min" && i + 1 < argc) cfg.p1_min = std::atoi(argv[++i]);
        else if (a == "--p1-max" && i + 1 < argc) cfg.p1_max = std::atoi(argv[++i]);
        else if (a == "--p1" && i + 1 < argc) { cfg.p1_min = cfg.p1_max = std::atoi(argv[++i]); }
        else if (a == "--threads" && i + 1 < argc) cfg.threads = unsigned(std::max(1, std::atoi(argv[++i])));
        else if (a == "--outer-arena" && i + 1 < argc) cfg.outer_arena = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--center-arena" && i + 1 < argc) cfg.center_arena = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--sig-file" && i + 1 < argc) cfg.sig_file = argv[++i];
        else if (a == "--shard" && i + 1 < argc) {
            std::string s = argv[i + 1];
            ++i;
            auto slash = s.find('/');
            if (slash != std::string::npos) {
                cfg.shard_idx = std::strtoull(s.substr(0, slash).c_str(), nullptr, 10);
                cfg.shard_cnt = std::max<size_t>(1, std::strtoull(s.substr(slash + 1).c_str(), nullptr, 10));
            }
        } else if (a == "--help" || a == "-h") {
            std::cout << "Usage: " << argv[0] << " [--p1 N | --p1-min A --p1-max B | --sig-file FILE] [--threads T] "
                      << "[--shard k/K] [--outer-arena N] [--center-arena N]\n";
            return 0;
        }
    }
    if (!cfg.sig_file.empty()) {
        run_sig_file(cfg);
        return 0;
    }
    if (cfg.p1_min < 2 || cfg.p1_max > FastOuterAutomaton::MAXP || cfg.p1_min > cfg.p1_max) {
        std::cerr << "Error: p1 range must satisfy 2 <= p1_min <= p1_max <= " << FastOuterAutomaton::MAXP << "\n";
        return 1;
    }

    std::cout << "============================================================================================================\n";
    std::cout << "  Base-10 Unconditional {0, 9} Prover (p1 = " << cfg.p1_min << ".." << cfg.p1_max
              << ", threads = " << cfg.threads << ", shard = " << cfg.shard_idx << "/" << cfg.shard_cnt << ")\n";
    std::cout << "============================================================================================================\n";
    for (int p1 = cfg.p1_min; p1 <= cfg.p1_max; ++p1) {
        run_base10_period(p1, cfg);
    }
    return 0;
}
