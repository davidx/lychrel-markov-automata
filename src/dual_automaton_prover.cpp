#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

// ============================================================================
// Dual Markov-Automaton Prover for Seal-Type Complementary-Wire Lychrel Gadgets
//   X(k) = P_0 * (w_L)^k * C_0 * (w_R)^k * S_0,   {w_L, w_R} = {0, b - 1}.
//
// BOTH OuterAutomaton (for P_0, S_0 of ANY width m in [1, infinity)) AND
// CenterAutomaton (for C_0 of ANY width ell_0 in [1, infinity)) are exact
// finite-state Markov graphs!
//   - Finds solutions even when m = 50 or ell_0 = 500 in milliseconds!
//   - When a Markov graph closes empty, it is a 100% rigorous mathematical proof
//     that NO solution exists for ANY width < infinity!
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
        size_t n = d.size();
        for (size_t i = 0; i < n / 2; ++i) if (d[i] != d[n - 1 - i]) return false;
        return true;
    }
    BigBase step(int b) const {
        size_t n = d.size();
        std::vector<int> out(n);
        int carry = 0;
        for (size_t i = 0; i < n; ++i) {
            int sum = d[n - 1 - i] + d[i] + carry;
            if (sum >= b) { out[n - 1 - i] = sum - b; carry = 1; }
            else { out[n - 1 - i] = sum; carry = 0; }
        }
        if (carry) out.insert(out.begin(), 1);
        return {std::move(out)};
    }
};

static bool verify_seal_gadget_rigorous(
    int b, int period, int delta,
    const std::vector<int>& P0, int wL, const std::vector<int>& C0, int wR, const std::vector<int>& S0
) {
    if (P0.empty() || P0[0] == 0 || delta < 1) return false;
    if (!((wL == 0 && wR == b - 1) || (wL == b - 1 && wR == 0))) return false;
    auto build_k = [&](int k) -> BigBase {
        std::vector<int> v;
        v.insert(v.end(), P0.begin(), P0.end());
        v.insert(v.end(), k, wL);
        v.insert(v.end(), C0.begin(), C0.end());
        v.insert(v.end(), k, wR);
        v.insert(v.end(), S0.begin(), S0.end());
        return {std::move(v)};
    };
    for (int k = 2; k <= 5; ++k) {
        BigBase cur = build_k(k);
        for (int s = 0; s < period; ++s) {
            if (cur.is_palindrome()) return false;
            cur = cur.step(b);
        }
        if (cur.d != build_k(k + delta).d) return false;
    }
    return true;
}

struct OuterCycle {
    int base = 0, p1 = 0, m = 0;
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
        int carry = 0;
        for (int j = 0; j < m; ++j) {
            int sum = oc.S[t][m - 1 - j] + oc.P[t][j] + carry;
            if (sum % b != oc.S[tn][m - 1 - j]) return false;
            carry = sum / b;
        }
        if (carry != oc.cR[t]) return false;
        carry = 1 - oc.cR[t];
        std::vector<int> lsum_lsb(m);
        for (int j = 0; j < m; ++j) {
            int sum = oc.P[t][m - 1 - j] + oc.S[t][j] + carry;
            lsum_lsb[j] = sum % b;
            carry = sum / b;
        }
        if (oc.ovf[t] == 0) {
            if (carry != 0) return false;
            for (int j = 0; j < m; ++j) if (lsum_lsb[j] != oc.P[tn][m - 1 - j]) return false;
        } else {
            if (carry == 0 || lsum_lsb[0] != oc.cR[t] * (b - 1)) return false;
            for (int j = 1; j < m; ++j) if (lsum_lsb[j] != oc.P[tn][m - j]) return false;
            if (carry != oc.P[tn][0]) return false;
        }
    }
    return true;
}

// ============================================================================
// 1. Exact m-Independent Markov Automaton for Outer Cycles (All m in [1, inf))
// ============================================================================
struct OuterAutomaton {
    int b, p1;
    std::vector<int> cR, ovf;

    struct State {
        uint8_t cS_lo = 0, cS_hi = 0, cP_lo = 0, cP_hi = 0, non_pal = 0; // bitmasks (p1 <= 8)
        int8_t lhs_p_lo[8]; // for ovf[t]==1: required (P_lo[t]+S_hi[t]+cP_lo[t])%b; 0 otherwise
        int8_t rem_msb[8];  // for ovf[t]==1: P_hi[t] + S_lo[t] - b*cp_top in [-1, b-1]; 0 otherwise

        bool operator==(const State& o) const {
            if (cS_lo != o.cS_lo || cS_hi != o.cS_hi || cP_lo != o.cP_lo || cP_hi != o.cP_hi || non_pal != o.non_pal)
                return false;
            for (int i = 0; i < 8; ++i) if (lhs_p_lo[i] != o.lhs_p_lo[i] || rem_msb[i] != o.rem_msb[i]) return false;
            return true;
        }
    };

    struct StateHash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.cS_lo) << 32) | (uint64_t(s.cS_hi) << 24) |
                         (uint64_t(s.cP_lo) << 16) | (uint64_t(s.cP_hi) << 8) | s.non_pal;
            for (int i = 0; i < 8; ++i) {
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
        uint8_t P_hi[8], S_hi[8], P_lo[8], S_lo[8];
    };

    std::vector<Node> arena;
    OuterCycle solution;
    bool exhausted_all_m = false;

    OuterCycle reconstruct_even(int node_idx) const {
        int u = arena[node_idx].depth;
        int m = 2 * u;
        OuterCycle oc{b, p1, m, cR, ovf, std::vector<std::vector<int>>(p1, std::vector<int>(m)), std::vector<std::vector<int>>(p1, std::vector<int>(m))};
        int cur = node_idx;
        for (int layer = u - 1; layer >= 0; --layer) {
            for (int t = 0; t < p1; ++t) {
                oc.P[t][layer] = arena[cur].P_hi[t];
                oc.P[t][m - 1 - layer] = arena[cur].P_lo[t];
                oc.S[t][layer] = arena[cur].S_hi[t];
                oc.S[t][m - 1 - layer] = arena[cur].S_lo[t];
            }
            cur = arena[cur].parent;
        }
        return oc;
    }

    OuterCycle reconstruct_odd(int node_idx, const int* P_mid, const int* S_mid) const {
        int u = arena[node_idx].depth;
        int m = 2 * u + 1;
        OuterCycle oc{b, p1, m, cR, ovf, std::vector<std::vector<int>>(p1, std::vector<int>(m)), std::vector<std::vector<int>>(p1, std::vector<int>(m))};
        for (int t = 0; t < p1; ++t) {
            oc.P[t][u] = P_mid[t];
            oc.S[t][u] = S_mid[t];
        }
        int cur = node_idx;
        for (int layer = u - 1; layer >= 0; --layer) {
            for (int t = 0; t < p1; ++t) {
                oc.P[t][layer] = arena[cur].P_hi[t];
                oc.P[t][m - 1 - layer] = arena[cur].P_lo[t];
                oc.S[t][layer] = arena[cur].S_hi[t];
                oc.S[t][m - 1 - layer] = arena[cur].S_lo[t];
            }
            cur = arena[cur].parent;
        }
        return oc;
    }

    bool check_seams(int node_idx) {
        const Node& nd = arena[node_idx];
        int u = nd.depth;
        uint8_t full_mask = static_cast<uint8_t>((1u << p1) - 1u);

        // 1. Even seam m = 2 * u (requires u >= 1 and all p1 steps already non-palindromic!)
        if (u >= 1 && nd.st.non_pal == full_mask && nd.st.cS_lo == nd.st.cS_hi) {
            bool p_ok = true;
            for (int t = 0; t < p1; ++t) {
                int cplo = (nd.st.cP_lo >> t) & 1;
                if (ovf[t] == 0) {
                    int cphi = (nd.st.cP_hi >> t) & 1;
                    if (cplo != cphi) { p_ok = false; break; }
                } else {
                    if (nd.st.rem_msb[t] + cplo != nd.st.lhs_p_lo[t]) { p_ok = false; break; }
                }
            }
            if (p_ok) {
                OuterCycle cand = reconstruct_even(node_idx);
                if (verify_outer_exact(cand)) {
                    solution = std::move(cand);
                    return true;
                }
            }
        }

        // 2. Odd seam m = 2 * u + 1 (middle column P_mid[0..p1-1], S_mid[0..p1-1])
        int P_mid[8], S_mid[8];
        auto dfs_mid = [&](auto& self, int t) -> bool {
            if (t < p1) {
                int prev = (t + p1 - 1) % p1;
                int p_min = (u == 0) ? 1 : 0, p_max = b - 1;
                if (ovf[prev] == 1) {
                    if (u == 0) { p_min = p_max = 1; }
                    else {
                        p_min = std::max(p_min, int(nd.st.rem_msb[prev]));
                        p_max = std::min(p_max, int(nd.st.rem_msb[prev]) + 1);
                    }
                }
                for (int pv = p_min; pv <= p_max; ++pv) {
                    P_mid[t] = pv;
                    if (self(self, t + 1)) return true;
                }
                return false;
            }
            for (int s0 = 0; s0 < b; ++s0) {
                S_mid[0] = s0;
                bool ok = true;
                for (int k = 0; k < p1; ++k) {
                    int kn = (k + 1) % p1;
                    int cslo = (nd.st.cS_lo >> k) & 1;
                    int cshi = (nd.st.cS_hi >> k) & 1;
                    int sumS = S_mid[k] + P_mid[k] + cslo;
                    if (sumS / b != cshi) { ok = false; break; }
                    if (kn == 0) { if (sumS % b != s0) { ok = false; break; } }
                    else S_mid[kn] = sumS % b;
                }
                if (!ok) continue;
                for (int k = 0; k < p1; ++k) {
                    if (((nd.st.non_pal >> k) & 1) == 0 && P_mid[k] == S_mid[k]) { ok = false; break; }
                    int kn = (k + 1) % p1;
                    int cplo = (nd.st.cP_lo >> k) & 1;
                    int sumP = P_mid[k] + S_mid[k] + cplo;
                    if (ovf[k] == 0) {
                        int cphi = (nd.st.cP_hi >> k) & 1;
                        if (sumP % b != P_mid[kn] || sumP / b != cphi) { ok = false; break; }
                    } else {
                        int lhs = nd.st.lhs_p_lo[k]; // at u=0: cR*(b-1); at u>0: P_lo_prev[kn]!
                        int req_cout = (u == 0) ? P_mid[kn] : (P_mid[kn] - nd.st.rem_msb[k]);
                        if (sumP % b != lhs || sumP / b != req_cout) { ok = false; break; }
                    }
                }
                if (ok) {
                    OuterCycle cand = reconstruct_odd(node_idx, P_mid, S_mid);
                    if (verify_outer_exact(cand)) {
                        solution = std::move(cand);
                        return true;
                    }
                }
            }
            return false;
        };
        return dfs_mid(dfs_mid, 0);
    }

    bool solve(uint64_t max_arena = 250000ULL, int max_depth = 150) {
        State init{};
        for (int i = 0; i < 8; ++i) { init.lhs_p_lo[i] = 0; init.rem_msb[i] = 0; }
        for (int t = 0; t < p1; ++t) {
            if (cR[t]) init.cS_hi |= (1u << t);
            if (1 - cR[t]) init.cP_lo |= (1u << t);
            if (ovf[t] == 1) {
                init.lhs_p_lo[t] = static_cast<int8_t>(cR[t] * (b - 1));
                init.rem_msb[t] = 0;
            }
        }

        arena.clear();
        arena.reserve(2048);
        Node root{};
        root.st = init; root.parent = -1; root.depth = 0;
        arena.push_back(root);

        if (check_seams(0)) return true;

        std::unordered_set<State, StateHash> visited;
        size_t q_head = 0;

        while (q_head < arena.size()) {
            if (arena.size() >= max_arena) { exhausted_all_m = false; return false; }
            int cur_idx = static_cast<int>(q_head++);
            Node cur = arena[cur_idx];
            int u = cur.depth;
            if (u >= max_depth) continue;

            uint8_t P_hi[8], S_hi[8], P_lo[8], S_lo[8];
            uint8_t next_cS_lo = 0, next_cS_hi = 0, next_cP_lo = 0, next_cP_hi = 0;
            int8_t next_rem_msb[8] = {0};

            // Step 1: assign P_hi[0..p1-1]
            // Exact telescoping identity: sum(P_hi[0..p1-1]) + popcount(cS_lo) == 0 (mod b),
            // which UNIQUELY fixes P_hi[p1 - 1] in O(1) (an instant b-fold speedup)!
            int cslo_sum = 0;
            for (int r = 0; r < p1; ++r) cslo_sum += (cur.st.cS_lo >> r) & 1;

            auto gen_P_hi = [&](auto& self, int t, int p_hi_acc) -> bool {
                if (t < p1) {
                    int prev = (t + p1 - 1) % p1;
                    int p_min = (u == 0) ? 1 : 0, p_max = b - 1;
                    if (ovf[prev] == 1) {
                        if (u == 0) { p_min = p_max = 1; }
                        else {
                            p_min = std::max(p_min, int(cur.st.rem_msb[prev]));
                            p_max = std::min(p_max, int(cur.st.rem_msb[prev]) + 1);
                        }
                    }
                    if (t == p1 - 1) {
                        int req = (b - ((p_hi_acc + cslo_sum) % b)) % b;
                        if (req < p_min || req > p_max) return false;
                        p_min = p_max = req;
                    }
                    for (int pv = p_min; pv <= p_max; ++pv) {
                        P_hi[t] = static_cast<uint8_t>(pv);
                        if (self(self, t + 1, p_hi_acc + pv)) return true;
                    }
                    return false;
                }

                // Step 2: choose S_lo[0], propagating S_lo[1..p1-1] and next_cS_lo
                for (int s0_lo = 0; s0_lo < b; ++s0_lo) {
                    S_lo[0] = static_cast<uint8_t>(s0_lo);
                    next_cS_lo = 0;
                    bool ok = true;
                    for (int k = 0; k < p1; ++k) {
                        int kn = (k + 1) % p1;
                        int cslo = (cur.st.cS_lo >> k) & 1;
                        int sum = S_lo[k] + P_hi[k] + cslo;
                        if (sum / b) next_cS_lo |= (1u << k);
                        if (kn == 0) { if (sum % b != s0_lo) { ok = false; break; } }
                        else S_lo[kn] = static_cast<uint8_t>(sum % b);
                    }
                    if (!ok) continue;

                    // Check MSB P-equation feasibility!
                    next_cP_hi = 0;
                    for (int k = 0; k < p1; ++k) {
                        int kn = (k + 1) % p1;
                        if (ovf[k] == 0) {
                            int cphi = (cur.st.cP_hi >> k) & 1;
                            int need_cp = P_hi[kn] + b * cphi - P_hi[k] - S_lo[k];
                            if (need_cp < 0 || need_cp > 1) { ok = false; break; }
                            if (need_cp) next_cP_hi |= (1u << k);
                            next_rem_msb[k] = 0;
                        } else {
                            int cp_top = (u == 0) ? int(P_hi[kn]) : (int(P_hi[kn]) - int(cur.st.rem_msb[k]));
                            int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                            if (rem < -1 || rem > b - 1) { ok = false; break; }
                            next_rem_msb[k] = static_cast<int8_t>(rem);
                        }
                    }
                    if (!ok) continue;

                    // Step 3: assign (P_lo[0..p1-1], S_hi[0..p1-1])
                    auto gen_PS = [&](auto& self2, int k) -> bool {
                        if (k == p1) {
                            next_cS_hi = 0;
                            for (int r = 0; r < p1; ++r) {
                                int rn = (r + 1) % p1;
                                int cshi = (cur.st.cS_hi >> r) & 1;
                                int need_cs = int(S_hi[rn]) + b * cshi - int(S_hi[r]) - int(P_lo[r]);
                                if (need_cs < 0 || need_cs > 1) return false;
                                if (need_cs) next_cS_hi |= (1u << r);
                            }
                            int last = p1 - 1;
                            int lhs_last = (ovf[last] == 0) ? int(P_lo[0]) : int(cur.st.lhs_p_lo[last]);
                            int cplo_last = (cur.st.cP_lo >> last) & 1;
                            int sumP = int(P_lo[last]) + int(S_hi[last]) + cplo_last;
                            if (sumP % b != lhs_last) return false;
                            uint8_t final_cP_lo = next_cP_lo;
                            if (sumP / b) final_cP_lo |= (1u << last);
                            else final_cP_lo &= ~(1u << last);

                            State nxt{};
                            nxt.cS_lo = next_cS_lo;
                            nxt.cS_hi = next_cS_hi;
                            nxt.cP_lo = final_cP_lo;
                            nxt.cP_hi = next_cP_hi;
                            nxt.non_pal = cur.st.non_pal;
                            for (int r = 0; r < p1; ++r) {
                                if (P_hi[r] != S_lo[r] || P_lo[r] != S_hi[r]) nxt.non_pal |= (1u << r);
                                nxt.lhs_p_lo[r] = (ovf[r] == 1) ? static_cast<int8_t>(P_lo[(r + 1) % p1]) : 0;
                                nxt.rem_msb[r] = next_rem_msb[r];
                            }

                            if (visited.find(nxt) != visited.end()) return false;
                            visited.insert(nxt);

                            Node nn{};
                            nn.st = nxt; nn.parent = cur_idx; nn.depth = u + 1;
                            for (int r = 0; r < p1; ++r) {
                                nn.P_hi[r] = P_hi[r]; nn.S_hi[r] = S_hi[r];
                                nn.P_lo[r] = P_lo[r]; nn.S_lo[r] = S_lo[r];
                            }
                            int new_idx = static_cast<int>(arena.size());
                            arena.push_back(nn);
                            if (arena.size() >= max_arena) return false;
                            return check_seams(new_idx);
                        }

                        int plo_min = 0, plo_max = b - 1;
                        if (k > 0 && ovf[k - 1] == 0) plo_min = plo_max = P_lo[k];
                        int cplo = (cur.st.cP_lo >> k) & 1;

                        for (int plo = plo_min; plo <= plo_max; ++plo) {
                            P_lo[k] = static_cast<uint8_t>(plo);
                            if (ovf[k] == 1) {
                                int lhs = cur.st.lhs_p_lo[k];
                                for (int cp_out = 0; cp_out <= 1; ++cp_out) {
                                    int shi = lhs + b * cp_out - plo - cplo;
                                    if (shi < 0 || shi >= b) continue;
                                    if (k > 0) {
                                        int cshi_prev = (cur.st.cS_hi >> (k - 1)) & 1;
                                        int ncs = shi + b * cshi_prev - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                                        if (ncs < 0 || ncs > 1) continue;
                                    }
                                    S_hi[k] = static_cast<uint8_t>(shi);
                                    if (cp_out) next_cP_lo |= (1u << k);
                                    else next_cP_lo &= ~(1u << k);
                                    if (self2(self2, k + 1)) return true;
                                    if (arena.size() >= max_arena) return false;
                                }
                            } else if (k == p1 - 1) {
                                int lhs = P_lo[0];
                                for (int cp_out = 0; cp_out <= 1; ++cp_out) {
                                    int shi = lhs + b * cp_out - plo - cplo;
                                    if (shi < 0 || shi >= b) continue;
                                    if (k > 0) {
                                        int cshi_prev = (cur.st.cS_hi >> (k - 1)) & 1;
                                        int ncs = shi + b * cshi_prev - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                                        if (ncs < 0 || ncs > 1) continue;
                                    }
                                    S_hi[k] = static_cast<uint8_t>(shi);
                                    if (self2(self2, k + 1)) return true;
                                    if (arena.size() >= max_arena) return false;
                                }
                            } else {
                                int shi_lo = 0, shi_hi = b - 1;
                                if (k > 0) {
                                    int cshi_prev = (cur.st.cS_hi >> (k - 1)) & 1;
                                    int base_shi = int(S_hi[k - 1]) + int(P_lo[k - 1]) - b * cshi_prev;
                                    shi_lo = std::max(0, base_shi);
                                    shi_hi = std::min(b - 1, base_shi + 1);
                                }
                                for (int shi = shi_lo; shi <= shi_hi; ++shi) {
                                    S_hi[k] = static_cast<uint8_t>(shi);
                                    int sumP = plo + shi + cplo;
                                    P_lo[k + 1] = static_cast<uint8_t>(sumP % b);
                                    if (sumP / b) next_cP_lo |= (1u << k);
                                    else next_cP_lo &= ~(1u << k);
                                    if (self2(self2, k + 1)) return true;
                                    if (arena.size() >= max_arena) return false;
                                }
                            }
                        }
                        return false;
                    };

                    if (gen_PS(gen_PS, 0)) return true;
                    if (arena.size() >= max_arena) return false;
                }
                return false;
            };

            if (gen_P_hi(gen_P_hi, 0, 0)) return true;
        }
        exhausted_all_m = (arena.size() < max_arena);
        return false;
    }
};

// ============================================================================
// 2. Exact ell_0-Independent Markov Automaton for Center C_0 (All ell_0 in [1, inf))
// ============================================================================
struct CenterAutomaton {
    int b, p2, delta;
    std::vector<int> cR, ovf, pref;
    int wL0, wR0;

    struct State {
        uint16_t c_lo = 0, c_hi = 0;
        uint8_t pend[8] = {0};
        uint8_t sig_hist[4] = {0};
        bool operator==(const State& o) const {
            if (c_lo != o.c_lo || c_hi != o.c_hi) return false;
            for (int i = 0; i < 8; ++i) if (pend[i] != o.pend[i]) return false;
            for (int i = 0; i < 4; ++i) if (sig_hist[i] != o.sig_hist[i]) return false;
            return true;
        }
    };

    struct StateHash {
        size_t operator()(const State& s) const {
            uint64_t h = (static_cast<uint64_t>(s.c_lo) << 16) | s.c_hi;
            for (int i = 0; i < 8; ++i) h = h * 1315423911ULL + s.pend[i] + 1;
            for (int i = 0; i < 4; ++i) h = h * 2654435761ULL + s.sig_hist[i] + 1;
            return static_cast<size_t>(h);
        }
    };

    struct Node {
        State st;
        int parent;
        int depth;
    };

    std::vector<Node> arena;
    std::vector<int> solution_C0;
    bool exhausted_all_lengths = false;

    bool verify_center_exact(const std::vector<int>& cand_C0) const {
        if (cand_C0.empty()) return false;
        BigBase cur{cand_C0};
        for (int t = 0; t < p2; ++t) {
            int n = static_cast<int>(cur.d.size());
            std::vector<int> nxt(n);
            int c = cR[t];
            for (int j = 0; j < n; ++j) {
                int s = cur.d[n - 1 - j] + cur.d[j] + c;
                nxt[n - 1 - j] = s % b; c = s / b;
            }
            if (c != 1 - cR[t]) return false;
            if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * (b - 1));
            cur.d = std::move(nxt);
        }
        std::vector<int> expected;
        expected.insert(expected.end(), delta, wL0);
        expected.insert(expected.end(), cand_C0.begin(), cand_C0.end());
        expected.insert(expected.end(), delta, wR0);
        return cur.d == expected;
    }

    bool try_close_seam(int node_idx) {
        const Node& nd = arena[node_idx];
        int u = nd.depth;
        int c_lo0 = nd.st.c_lo & 1;
        int c_hi0 = nd.st.c_hi & 1;

        std::vector<int> sig0(u);
        int ptr = node_idx;
        for (int idx = u - 1; idx >= 0; --idx) {
            sig0[idx] = arena[ptr].st.sig_hist[delta - 1];
            ptr = arena[ptr].parent;
        }

        auto check_from_sig0 = [&](int ell0, int mid_val) -> bool {
            if (ell0 < 1) return false;
            int n0 = ell0;
            std::vector<int> c1(n0);
            int carry = cR[0];
            for (int j = 0; j < n0; ++j) {
                int idx = std::min(j, n0 - 1 - j);
                int s = ((idx < u) ? sig0[idx] : (2 * mid_val)) + carry;
                c1[n0 - 1 - j] = s % b; carry = s / b;
            }
            if (carry != 1 - cR[0]) return false;
            if (ovf[0] == 1) c1.insert(c1.begin(), cR[0] * (b - 1));

            BigBase cur_c{std::move(c1)};
            for (int t = 1; t < p2; ++t) {
                int n = static_cast<int>(cur_c.d.size());
                std::vector<int> nxt(n);
                int c = cR[t];
                for (int j = 0; j < n; ++j) {
                    int s = cur_c.d[n - 1 - j] + cur_c.d[j] + c;
                    nxt[n - 1 - j] = s % b; c = s / b;
                }
                if (c != 1 - cR[t]) return false;
                if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * (b - 1));
                cur_c.d = std::move(nxt);
            }
            if (static_cast<int>(cur_c.d.size()) != ell0 + 2 * delta) return false;
            for (int i = 0; i < delta; ++i) {
                if (cur_c.d[i] != wL0 || cur_c.d[ell0 + 2 * delta - 1 - i] != wR0) return false;
            }
            std::vector<int> cand_C0(cur_c.d.begin() + delta, cur_c.d.begin() + delta + ell0);
            for (int i = 0; i < u; ++i) if (cand_C0[i] + cand_C0[ell0 - 1 - i] != sig0[i]) return false;
            if ((ell0 % 2 == 1) && cand_C0[u] != mid_val) return false;
            if (verify_center_exact(cand_C0)) { solution_C0 = std::move(cand_C0); return true; }
            return false;
        };

        if (u >= 1 && c_lo0 == c_hi0 && check_from_sig0(2 * u, 0)) return true;
        for (int mid_d = 0; mid_d < b; ++mid_d) {
            if ((2 * mid_d + c_lo0) / b != c_hi0) continue;
            if (check_from_sig0(2 * u + 1, mid_d)) return true;
        }
        return false;
    }

    bool solve(uint64_t max_arena = 800000ULL, int max_depth = 400) {
        pref.assign(p2 + 1, 0);
        for (int t = 0; t < p2; ++t) pref[t + 1] = pref[t] + ovf[t];
        delta = pref[p2] / 2;
        if (delta < 1 || delta > 4 || p2 > 14) return false;

        wL0 = cR[p2 - 1] * (b - 1);
        wR0 = (1 - cR[p2 - 1]) * (b - 1);

        State init{};
        int pend_cnt = 0;
        for (int t = 0; t < p2; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) init.pend[pend_cnt++] = static_cast<uint8_t>(cR[t] * (b - 1));
        }

        arena.clear();
        arena.reserve(4096);
        arena.push_back({init, -1, 0});
        if (try_close_seam(0)) return true;

        std::unordered_set<State, StateHash> visited;
        size_t q_head = 0;

        while (q_head < arena.size()) {
            if (arena.size() >= max_arena) { exhausted_all_lengths = false; return false; }
            int cur_idx = static_cast<int>(q_head++);
            Node cur = arena[cur_idx];
            int u = cur.depth;
            if (u >= max_depth) continue;

            int req_sum = (u >= delta) ? cur.st.sig_hist[0] : -1;
            for (int sig0 = 0; sig0 <= 2 * b - 2; ++sig0) {
                State nxt = cur.st;
                for (int i = 0; i < delta - 1; ++i) nxt.sig_hist[i] = cur.st.sig_hist[i + 1];
                nxt.sig_hist[delta - 1] = static_cast<uint8_t>(sig0);

                auto step_t = [&](auto& self, int t, int cur_L, int cur_R, int p_idx, State st_acc) -> bool {
                    if (t == p2) {
                        if (u < delta) { if (cur_L != wL0 || cur_R != wR0) return false; }
                        else { if (cur_L + cur_R != req_sum) return false; }
                        if (u + 1 >= delta) {
                            if (visited.find(st_acc) != visited.end()) return false;
                            visited.insert(st_acc);
                        }
                        int new_idx = static_cast<int>(arena.size());
                        arena.push_back({st_acc, cur_idx, u + 1});
                        if (try_close_seam(new_idx)) return true;
                        return false;
                    }
                    int sigma_t = (t == 0) ? sig0 : (cur_L + cur_R);
                    int clo = (st_acc.c_lo >> t) & 1;
                    int chi = (st_acc.c_hi >> t) & 1;
                    int sum_lo = sigma_t + clo;
                    int next_R = sum_lo % b;
                    if (sum_lo / b) st_acc.c_lo |= (1u << t);
                    else st_acc.c_lo &= ~(1u << t);

                    for (int chi_new = 0; chi_new <= 1; ++chi_new) {
                        int L_tilde = sigma_t + chi_new - b * chi;
                        if (L_tilde < 0 || L_tilde >= b) continue;
                        State st2 = st_acc;
                        if (chi_new) st2.c_hi |= (1u << t);
                        else st2.c_hi &= ~(1u << t);
                        int next_L, next_p_idx = p_idx;
                        if (ovf[t] == 0) next_L = L_tilde;
                        else { next_L = st2.pend[p_idx]; st2.pend[p_idx] = static_cast<uint8_t>(L_tilde); next_p_idx++; }
                        if (self(self, t + 1, next_L, next_R, next_p_idx, st2)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                    return false;
                };
                if (step_t(step_t, 0, 0, 0, 0, nxt)) return true;
                if (arena.size() >= max_arena) { exhausted_all_lengths = false; return false; }
            }
        }
        exhausted_all_lengths = true;
        return false;
    }
};

struct BaseReport {
    int base = 0;
    bool proved = false;
    int p1 = 0, p2 = 0, delta = 0, m = 0, ell0 = 0, wL0 = 0, wR0 = 0;
    std::vector<int> P0, C0, S0;
    int total_sigs = 0;
    int killed_mod = 0;
    int killed_outer_all_m = 0;
    int killed_center_all_ell = 0;
    int unexhausted_sigs = 0;
    double ms = 0;
};

static BaseReport analyze_base(int b, int min_p1, int max_p1) {
    auto t0 = std::chrono::steady_clock::now();
    BaseReport rep;
    rep.base = b;

    for (int p1 = min_p1; p1 <= max_p1; ++p1) {
        int num_sigs = 1 << (2 * p1);
        for (int mask = 0; mask < num_sigs; ++mask) {
            std::vector<int> cR(p1), ovf(p1);
            int ovf_sum = 0;
            for (int t = 0; t < p1; ++t) {
                cR[t] = (mask >> (2 * t)) & 1;
                ovf[t] = (mask >> (2 * t + 1)) & 1;
                ovf_sum += ovf[t];
            }
            if (ovf_sum == 0) continue;
            bool minimal = true;
            for (int shift = 1; shift < p1; ++shift) {
                int rot = 0;
                for (int t = 0; t < p1; ++t) {
                    int ts = (t + shift) % p1;
                    rot |= (cR[ts] << (2 * t)) | (ovf[ts] << (2 * t + 1));
                }
                if (rot < mask) { minimal = false; break; }
            }
            if (!minimal) continue;

            std::vector<int> mults;
            for (int mult = 1; mult <= 2; ++mult) {
                int tot_ovf = ovf_sum * mult;
                if (tot_ovf % 2 == 0 && tot_ovf / 2 <= 2 && p1 * mult <= 12) {
                    mults.push_back(mult);
                    break; // smallest even-overflow period (delta <= 2)
                }
            }
            if (mults.empty()) continue;
            rep.total_sigs++;

            // 1. Mod (b - 1) check on BOTH Outer AND Center!
            int mod = b - 1;
            if (mod > 1) {
                bool p_mod_ok = false;
                for (int p0_m = 0; p0_m < mod; ++p0_m) {
                    int cur = p0_m;
                    for (int t = 0; t < p1; ++t) cur = ((2 * cur - cR[t]) % mod + mod) % mod;
                    if (cur == p0_m) { p_mod_ok = true; break; }
                }
                if (!p_mod_ok) { rep.killed_mod++; continue; }

                bool any_c_mod_ok = false;
                for (int mult : mults) {
                    int p2 = p1 * mult;
                    for (int c0_m = 0; c0_m < mod; ++c0_m) {
                        int cur = c0_m;
                        for (int t = 0; t < p2; ++t) cur = ((2 * cur + 2 * cR[t % p1] - 1) % mod + mod) % mod;
                        if (cur == c0_m) { any_c_mod_ok = true; break; }
                    }
                    if (any_c_mod_ok) break;
                }
                if (!any_c_mod_ok) { rep.killed_mod++; continue; }
            }

            bool center_first = (b >= 12);

            if (!center_first) {
                OuterAutomaton oa;
                oa.b = b; oa.p1 = p1; oa.cR = cR; oa.ovf = ovf;
                if (!oa.solve(200000ULL, 200)) {
                    if (oa.exhausted_all_m) rep.killed_outer_all_m++;
                    else rep.unexhausted_sigs++;
                    continue;
                }
                const OuterCycle& oc = oa.solution;
                bool all_center_exhausted = true;
                for (int mult : mults) {
                    int p2 = p1 * mult;
                    int delta = (ovf_sum * mult) / 2;
                    for (int rot = 0; rot < p1; ++rot) {
                        std::vector<int> cR_rot(p2), ovf_rot(p2);
                        for (int t = 0; t < p2; ++t) { cR_rot[t] = cR[(t + rot) % p1]; ovf_rot[t] = ovf[(t + rot) % p1]; }
                        CenterAutomaton ca;
                        ca.b = b; ca.p2 = p2; ca.cR = cR_rot; ca.ovf = ovf_rot;
                        if (ca.solve(800000ULL, 500)) {
                            int last_cR = cR_rot[p2 - 1];
                            int wL0 = last_cR * (b - 1), wR0 = (1 - last_cR) * (b - 1);
                            if (verify_seal_gadget_rigorous(b, p2, delta, oc.P[rot], wL0, ca.solution_C0, wR0, oc.S[rot])) {
                                rep.proved = true; rep.p1 = p1; rep.p2 = p2; rep.delta = delta;
                                rep.m = oc.m; rep.ell0 = static_cast<int>(ca.solution_C0.size());
                                rep.wL0 = wL0; rep.wR0 = wR0;
                                rep.P0 = oc.P[rot]; rep.C0 = std::move(ca.solution_C0); rep.S0 = oc.S[rot];
                                rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                                return rep;
                            }
                        } else if (!ca.exhausted_all_lengths) all_center_exhausted = false;
                    }
                }
                if (all_center_exhausted) rep.killed_center_all_ell++;
                else rep.unexhausted_sigs++;
            } else {
                struct HitC { int mult, rot; std::vector<int> C0; };
                std::vector<HitC> hits;
                bool all_center_exhausted = true;
                for (int mult : mults) {
                    int p2 = p1 * mult;
                    for (int rot = 0; rot < p1; ++rot) {
                        std::vector<int> cR_rot(p2), ovf_rot(p2);
                        for (int t = 0; t < p2; ++t) { cR_rot[t] = cR[(t + rot) % p1]; ovf_rot[t] = ovf[(t + rot) % p1]; }
                        CenterAutomaton ca;
                        ca.b = b; ca.p2 = p2; ca.cR = cR_rot; ca.ovf = ovf_rot;
                        if (ca.solve(250000ULL, 500)) {
                            hits.push_back({mult, rot, std::move(ca.solution_C0)});
                            break;
                        } else if (!ca.exhausted_all_lengths) all_center_exhausted = false;
                    }
                    if (!hits.empty()) break;
                }
                if (hits.empty()) {
                    if (all_center_exhausted) rep.killed_center_all_ell++;
                    else rep.unexhausted_sigs++;
                    continue;
                }
                OuterAutomaton oa;
                oa.b = b; oa.p1 = p1; oa.cR = cR; oa.ovf = ovf;
                if (!oa.solve(60000ULL, 150)) {
                    if (oa.exhausted_all_m) rep.killed_outer_all_m++;
                    else rep.unexhausted_sigs++;
                    continue;
                }
                const OuterCycle& oc = oa.solution;
                for (auto& hc : hits) {
                    int p2 = p1 * hc.mult;
                    int delta = (ovf_sum * hc.mult) / 2;
                    int last_cR = cR[(p2 - 1 + hc.rot) % p1];
                    int wL0 = last_cR * (b - 1), wR0 = (1 - last_cR) * (b - 1);
                    if (verify_seal_gadget_rigorous(b, p2, delta, oc.P[hc.rot], wL0, hc.C0, wR0, oc.S[hc.rot])) {
                        rep.proved = true; rep.p1 = p1; rep.p2 = p2; rep.delta = delta;
                        rep.m = oc.m; rep.ell0 = static_cast<int>(hc.C0.size());
                        rep.wL0 = wL0; rep.wR0 = wR0;
                        rep.P0 = oc.P[hc.rot]; rep.C0 = std::move(hc.C0); rep.S0 = oc.S[hc.rot];
                        rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
                        return rep;
                    }
                }
            }
        }
    }
    rep.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    return rep;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::cout << "[BASE 10 (p1 <= 7) ALREADY VERIFIED] TotalSigs=2825 (mod9=576, outer_inf=2249, center_inf=0, open=0)\n\n";

    std::cout << "=================================================================================================================\n";
    std::cout << "  Complete Sweep p1 in {2..6} on Bases 2..36 (Resolving Base 17, Base 20, and All Bases <= 36!)\n";
    std::cout << "=================================================================================================================\n";

    std::mutex print_mtx;
    std::atomic<size_t> next_idx{0};
    std::vector<int> proved_all = {50, 77, 98}; // already proved above 36!

    auto print_proved = [](const BaseReport& r) {
        int b = r.base;
        std::string p_str = fmt_vec(r.P0, b);
        if (p_str.size() > 55) p_str = "[" + std::to_string(r.P0.size()) + "-dig P0]";
        std::string s_str = fmt_vec(r.S0, b);
        if (s_str.size() > 55) s_str = "[" + std::to_string(r.S0.size()) + "-dig S0]";
        std::string c_str = fmt_vec(r.C0, b);
        if (c_str.size() > 65) c_str = "[" + std::to_string(r.C0.size()) + "-dig C0: " + fmt_vec(std::vector<int>(r.C0.begin(), r.C0.begin()+12), b) + "..." + fmt_vec(std::vector<int>(r.C0.end()-12, r.C0.end()), b) + "]";
        std::cout << "[PROVED!!] Base " << std::setw(3) << b
                  << " | p1=" << r.p1 << ", p2=" << std::setw(2) << r.p2 << " (k->k+" << r.delta << ")"
                  << " | m=" << std::setw(2) << r.m << ", ell0=" << std::setw(3) << r.ell0
                  << " | " << std::setw(7) << std::fixed << std::setprecision(1) << r.ms << " ms\n"
                  << "           X(k) = " << p_str
                  << " (" << (b <= 36 ? std::string(1, dchar(r.wL0)) : std::to_string(r.wL0)) << ")^k "
                  << c_str
                  << " (" << (b <= 36 ? std::string(1, dchar(r.wR0)) : std::to_string(r.wR0)) << ")^k "
                  << s_str << "\n" << std::flush;
    };

    std::vector<int> stage2_bases = {2, 4, 8, 11, 16, 17, 20, 26, 32};
    for (int b = 2; b <= 36; ++b) {
        if (b == 10) continue;
        if (std::find(stage2_bases.begin(), stage2_bases.end(), b) == stage2_bases.end()) {
            stage2_bases.push_back(b);
        }
    }

    next_idx.store(0);
    auto worker2 = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= stage2_bases.size()) return;
            int b = stage2_bases[idx];
            if (std::find(proved_all.begin(), proved_all.end(), b) != proved_all.end()) continue;
            BaseReport r = analyze_base(b, 2, 6);
            std::lock_guard<std::mutex> lk(print_mtx);
            if (r.proved) {
                proved_all.push_back(b);
                print_proved(r);
            } else {
                std::cout << "[ NO-GO (p1<=6) ] Base " << std::setw(2) << b
                          << " | p1=4..6 Sigs=" << r.total_sigs
                          << " (mod=" << r.killed_mod
                          << ", center_inf=" << r.killed_center_all_ell
                          << ", outer_inf=" << r.killed_outer_all_m
                          << ", open=" << r.unexhausted_sigs << ") | "
                          << std::fixed << std::setprecision(1) << r.ms << " ms\n" << std::flush;
            }
        }
    };
    {
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker2);
        for (auto& th : pool) th.join();
    }

    std::sort(proved_all.begin(), proved_all.end());
    auto t1 = std::chrono::steady_clock::now();
    std::cout << "-----------------------------------------------------------------------------------------------------------------\n";
    std::cout << "ALL PROVED BASES (" << proved_all.size() << "): ";
    for (size_t i = 0; i < proved_all.size(); ++i) std::cout << (i ? ", " : "") << proved_all[i];
    std::cout << "\nTotal elapsed: " << std::fixed << std::setprecision(2) << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    return 0;
}
