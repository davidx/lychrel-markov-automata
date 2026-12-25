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
#include <unordered_map>
#include <unordered_set>
#include <vector>

// ============================================================================
// Factored 64-Bit Prefix-Suffix OuterAutomaton + 128-Bit Flat-Hash Center Prover
// ============================================================================
// Packs Half-A state (cS_lo, cP_hi, rem_msb[ovf]) into a single uint64_t (8 B)
// and Half-B state (cS_hi, cP_lo, lhs_p_lo[ovf]) into a single uint64_t (8 B)!
// Uses zero-allocation open-addressing FlatHashSet64 + exact depth-termination
// (`deadA`: when A_U == empty, R_u = A_u x B_u == empty for all u >= U, so B_u
// never needs expansion past u = U - 1!).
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

using u128 = unsigned __int128;
static constexpr u128 EMPTY_KEY = ~u128(0);

struct FlatHashSet128 {
    std::vector<u128> table;
    uint64_t mask = 0, count = 0;
    void init_capacity(uint64_t max_elements) {
        uint64_t cap = 1024;
        while (cap < max_elements + (max_elements >> 1)) cap <<= 1;
        table.assign(cap, EMPTY_KEY);
        mask = cap - 1; count = 0;
    }
    static inline uint64_t hash128(u128 x) {
        uint64_t lo = uint64_t(x), hi = uint64_t(x >> 64);
        lo ^= hi * 0x9ddfea08eb382d69ULL;
        lo ^= (lo >> 33); lo *= 0xff51afd7ed558ccdULL;
        lo ^= (lo >> 33); lo *= 0xc4ceb9fe1a85ec53ULL;
        lo ^= (lo >> 33);
        return lo;
    }
    inline bool insert(u128 key) {
        uint64_t idx = hash128(key) & mask;
        while (true) {
            u128 cur = table[idx];
            if (cur == key) return false;
            if (cur == EMPTY_KEY) { table[idx] = key; ++count; return true; }
            idx = (idx + 1) & mask;
        }
    }
    inline bool contains(u128 key) const {
        uint64_t idx = hash128(key) & mask;
        while (true) {
            u128 cur = table[idx];
            if (cur == key) return true;
            if (cur == EMPTY_KEY) return false;
            idx = (idx + 1) & mask;
        }
    }
};

struct FactoredOuterProver64 {
    static constexpr int MAXP = 16;
    int b = 10, p1 = 0, n_ovf = 0;
    std::vector<int> cR, ovf;
    int ovf_pos[MAXP] = {0};
    uint16_t non_ovf_mask = 0;
    OuterCycle solution;

    struct HalfA { uint16_t cS_lo = 0, cP_hi = 0; int8_t rem_msb[MAXP] = {0}; };
    struct HalfB { uint16_t cS_hi = 0, cP_lo = 0; int8_t lhs_p_lo[MAXP] = {0}; };

    void init_meta() {
        n_ovf = 0; non_ovf_mask = 0;
        for (int t = 0; t < p1; ++t) {
            if (ovf[t] == 1) ovf_pos[n_ovf++] = t;
            else non_ovf_mask |= uint16_t(1u << t);
        }
    }

    // 32 bits for carries + 8 * n_ovf <= 96 bits = <= 128 bits (works for ANY base b <= 250 and p1 <= 15)!
    inline u128 packA(const HalfA& a) const {
        u128 v = u128(a.cS_lo) | (u128(a.cP_hi & non_ovf_mask) << 16);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            v |= (u128(uint8_t(a.rem_msb[ovf_pos[i]] + 1)) << sh);
            sh += 8;
        }
        return v;
    }
    inline void unpackA(u128 v, HalfA& a) const {
        a = HalfA{};
        a.cS_lo = uint16_t(v & 0xFFFFu);
        a.cP_hi = uint16_t((v >> 16) & 0xFFFFu);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            a.rem_msb[ovf_pos[i]] = int8_t(uint8_t((v >> sh) & 0xFFu)) - 1;
            sh += 8;
        }
    }
    inline u128 packB(const HalfB& bs) const {
        u128 v = u128(bs.cS_hi) | (u128(bs.cP_lo) << 16);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            v |= (u128(uint8_t(bs.lhs_p_lo[ovf_pos[i]])) << sh);
            sh += 8;
        }
        return v;
    }
    inline void unpackB(u128 v, HalfB& bs) const {
        bs = HalfB{};
        bs.cS_hi = uint16_t(v & 0xFFFFu);
        bs.cP_lo = uint16_t((v >> 16) & 0xFFFFu);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            bs.lhs_p_lo[ovf_pos[i]] = int8_t(uint8_t((v >> sh) & 0xFFu));
            sh += 8;
        }
    }

    struct WitA { u128 pk; int parent; uint8_t P_hi[MAXP], S_lo[MAXP]; };
    struct WitB { u128 pk; int parent; uint8_t P_lo[MAXP], S_hi[MAXP]; };

    void expandA_fast(u128 pk_cur, int u, FlatHashSet128& vis, std::vector<u128>& out_q,
                      std::vector<WitA>* wit, int parent_idx) const {
        HalfA cur; unpackA(pk_cur, cur);
        uint8_t P_hi[MAXP] = {0}, S_lo[MAXP] = {0};
        int8_t next_rem_msb[MAXP] = {0};
        int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
        if (ovf[p1 - 1] == 1) {
            if (u == 0) p0_min = p0_max = 1;
            else { p0_min = std::max(p0_min, int(cur.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(cur.rem_msb[p1 - 1]) + 1); }
        }
        auto prop = [&](auto& self, int k, uint16_t acc_cS_lo, uint16_t acc_cP_hi) -> void {
            int cslo = (cur.cS_lo >> k) & 1;
            int sumS = int(S_lo[k]) + int(P_hi[k]) + cslo;
            int s_next = sumS % b;
            if (sumS / b) acc_cS_lo |= uint16_t(1u << k);
            if (k == p1 - 1) {
                if (s_next != int(S_lo[0])) return;
                if (ovf[k] == 0) {
                    int cphi = (cur.cP_hi >> k) & 1;
                    int ncp = int(P_hi[0]) + b * cphi - int(P_hi[k]) - int(S_lo[k]);
                    if (ncp < 0 || ncp > 1) return;
                    if (ncp) acc_cP_hi |= uint16_t(1u << k);
                    next_rem_msb[k] = 0;
                } else {
                    int cp_top = (u == 0) ? int(P_hi[0]) : (int(P_hi[0]) - int(cur.rem_msb[k]));
                    int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                    if (rem < -1 || rem > b - 1) return;
                    next_rem_msb[k] = int8_t(rem);
                }
                HalfA nxt{}; nxt.cS_lo = acc_cS_lo; nxt.cP_hi = uint16_t(acc_cP_hi & non_ovf_mask);
                for (int i = 0; i < n_ovf; ++i) nxt.rem_msb[ovf_pos[i]] = next_rem_msb[ovf_pos[i]];
                u128 pk = packA(nxt);
                if (vis.insert(pk)) {
                    out_q.push_back(pk);
                    if (wit) {
                        WitA w{}; w.pk = pk; w.parent = parent_idx;
                        std::memcpy(w.P_hi, P_hi, p1); std::memcpy(w.S_lo, S_lo, p1);
                        wit->push_back(w);
                    }
                }
                return;
            }
            S_lo[k + 1] = uint8_t(s_next);
            if (ovf[k] == 0) {
                int cphi = (cur.cP_hi >> k) & 1;
                for (int ncp = 0; ncp <= 1; ++ncp) {
                    int ph_next = int(P_hi[k]) + int(S_lo[k]) + ncp - b * cphi;
                    if (ph_next < (u == 0 ? 1 : 0) || ph_next >= b) continue;
                    P_hi[k + 1] = uint8_t(ph_next); next_rem_msb[k] = 0;
                    self(self, k + 1, acc_cS_lo, uint16_t(acc_cP_hi | (ncp ? (1u << k) : 0u)));
                }
            } else {
                int ph_min = (u == 0) ? 1 : std::max(0, int(cur.rem_msb[k]));
                int ph_max = (u == 0) ? 1 : std::min(b - 1, int(cur.rem_msb[k]) + 1);
                for (int ph_next = ph_min; ph_next <= ph_max; ++ph_next) {
                    int cp_top = (u == 0) ? ph_next : (ph_next - int(cur.rem_msb[k]));
                    int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                    if (rem < -1 || rem > b - 1) continue;
                    P_hi[k + 1] = uint8_t(ph_next); next_rem_msb[k] = int8_t(rem);
                    self(self, k + 1, acc_cS_lo, acc_cP_hi);
                }
            }
        };
        for (int ph0 = p0_min; ph0 <= p0_max; ++ph0) {
            P_hi[0] = uint8_t(ph0);
            for (int sl0 = 0; sl0 < b; ++sl0) { S_lo[0] = uint8_t(sl0); prop(prop, 0, 0, 0); }
        }
    }

    void expandB_fast(u128 pk_cur, uint64_t max_b, FlatHashSet128& vis, std::vector<u128>& out_q,
                      std::vector<WitB>* wit, int parent_idx) const {
        if (p1 < 2 || p1 >= MAXP || vis.count >= max_b) return;
        HalfB cur; unpackB(pk_cur, cur);
        uint8_t P_lo[MAXP] = {0}, S_hi[MAXP] = {0};
        auto gen_PS = [&](auto& self2, int k, uint16_t acc_cP_lo, uint16_t acc_cS_hi) -> void {
            if (vis.count >= max_b) return;
            if (k == p1) {
                int last = p1 - 1;
                int cshi_l = (cur.cS_hi >> last) & 1;
                int need_cs = int(S_hi[0]) + b * cshi_l - int(S_hi[last]) - int(P_lo[last]);
                if (need_cs < 0 || need_cs > 1) return;
                if (need_cs) acc_cS_hi |= uint16_t(1u << last);
                int lhs_last = (ovf[last] == 0) ? int(P_lo[0]) : int(cur.lhs_p_lo[last]);
                int sumP = int(P_lo[last]) + int(S_hi[last]) + ((cur.cP_lo >> last) & 1);
                if (sumP % b != lhs_last) return;
                if (sumP / b) acc_cP_lo |= uint16_t(1u << last);
                HalfB nxt{}; nxt.cS_hi = acc_cS_hi; nxt.cP_lo = acc_cP_lo;
                for (int i = 0; i < n_ovf; ++i) { int r = ovf_pos[i]; nxt.lhs_p_lo[r] = int8_t(P_lo[(r + 1) % p1]); }
                u128 pk = packB(nxt);
                if (vis.insert(pk)) {
                    out_q.push_back(pk);
                    if (wit) {
                        WitB w{}; w.pk = pk; w.parent = parent_idx;
                        std::memcpy(w.P_lo, P_lo, p1); std::memcpy(w.S_hi, S_hi, p1);
                        wit->push_back(w);
                    }
                }
                return;
            }
            int plo_min = 0, plo_max = b - 1;
            if (k > 0 && ovf[k - 1] == 0) plo_min = plo_max = P_lo[k];
            int cplo = (cur.cP_lo >> k) & 1;
            for (int plo = plo_min; plo <= plo_max; ++plo) {
                P_lo[k] = uint8_t(plo);
                int shi_min = 0, shi_max = b - 1;
                if (k > 0) {
                    int cshi_p = (cur.cS_hi >> (k - 1)) & 1;
                    int base_shi = int(S_hi[k - 1]) + int(P_lo[k - 1]) - b * cshi_p;
                    shi_min = std::max(0, base_shi); shi_max = std::min(b - 1, base_shi + 1);
                }
                if (ovf[k] == 1 || k == p1 - 1) {
                    int lhs = (ovf[k] == 1) ? int(cur.lhs_p_lo[k]) : int(P_lo[0]);
                    for (int cp_out = 0; cp_out <= 1; ++cp_out) {
                        int shi = lhs + b * cp_out - plo - cplo;
                        if (shi < shi_min || shi > shi_max) continue;
                        S_hi[k] = uint8_t(shi);
                        uint16_t n_cS = acc_cS_hi;
                        if (k > 0) {
                            int ncs = shi + b * ((cur.cS_hi >> (k - 1)) & 1) - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                            if (ncs) n_cS |= uint16_t(1u << (k - 1));
                        }
                        uint16_t n_cP = uint16_t(acc_cP_lo | ((ovf[k] == 1 && cp_out) ? (1u << k) : 0u));
                        self2(self2, k + 1, n_cP, n_cS);
                    }
                } else {
                    for (int shi = shi_min; shi <= shi_max; ++shi) {
                        S_hi[k] = uint8_t(shi);
                        uint16_t n_cS = acc_cS_hi;
                        if (k > 0) {
                            int ncs = shi + b * ((cur.cS_hi >> (k - 1)) & 1) - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                            if (ncs) n_cS |= uint16_t(1u << (k - 1));
                        }
                        int sumP = plo + shi + cplo;
                        P_lo[k + 1] = uint8_t(sumP % b);
                        uint16_t n_cP = uint16_t(acc_cP_lo | ((sumP / b) ? (1u << k) : 0u));
                        self2(self2, k + 1, n_cP, n_cS);
                    }
                }
            }
        };
        gen_PS(gen_PS, 0, 0, 0);
    }

    // Enumerates ALL target Half-B packed keys that could EVER form an even or odd seam with listA at depth u!
    void build_seam_targets_B(const std::vector<u128>& listA, int u, FlatHashSet128& targetsB) const {
        int P_mid[MAXP], S_mid[MAXP];
        int8_t req_lhs[MAXP] = {0};
        for (u128 pkA : listA) {
            HalfA a; unpackA(pkA, a);
            // 1. Even seam targets (u >= 1): 2^n_ovf <= 128 choices of ovf bits of cP_lo!
            if (u >= 1) {
                int combos = 1 << n_ovf;
                for (int mask = 0; mask < combos; ++mask) {
                    HalfB reqB{};
                    reqB.cS_hi = a.cS_lo;
                    reqB.cP_lo = uint16_t(a.cP_hi & non_ovf_mask);
                    bool ok = true;
                    for (int i = 0; i < n_ovf; ++i) {
                        int t = ovf_pos[i];
                        int bit = (mask >> i) & 1;
                        if (bit) reqB.cP_lo |= uint16_t(1u << t);
                        int lhs = int(a.rem_msb[t]) + bit;
                        if (lhs < 0 || lhs >= b) { ok = false; break; }
                        reqB.lhs_p_lo[t] = int8_t(lhs);
                    }
                    if (ok) targetsB.insert(packB(reqB));
                }
            }
            // 2. Odd seam targets:
            int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
            if (ovf[p1 - 1] == 1) {
                if (u == 0) p0_min = p0_max = 1;
                else { p0_min = std::max(p0_min, int(a.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(a.rem_msb[p1 - 1]) + 1); }
            }
            for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
                P_mid[0] = pm0;
                for (int sm0 = 0; sm0 < b; ++sm0) {
                    S_mid[0] = sm0;
                    auto step_mid = [&](auto& self, int k, uint16_t acc_cS_hi, uint16_t acc_cP_lo) -> void {
                        int cslo = (a.cS_lo >> k) & 1;
                        int sumS = S_mid[k] + P_mid[k] + cslo;
                        int cshi = sumS / b;
                        if (cshi > 1) return;
                        if (cshi) acc_cS_hi |= uint16_t(1u << k);
                        int s_next = sumS % b;
                        if (k == p1 - 1) {
                            if (s_next != S_mid[0]) return;
                            for (int cplo = 0; cplo <= 1; ++cplo) {
                                int sumP = P_mid[k] + S_mid[k] + cplo;
                                uint16_t n_cP = uint16_t(acc_cP_lo | (cplo ? (1u << k) : 0u));
                                if (ovf[k] == 0) {
                                    if (sumP % b != P_mid[0] || sumP / b != ((a.cP_hi >> k) & 1)) continue;
                                    req_lhs[k] = 0;
                                } else {
                                    int req_cout = (u == 0) ? P_mid[0] : (P_mid[0] - a.rem_msb[k]);
                                    if (sumP / b != req_cout) continue;
                                    req_lhs[k] = int8_t(sumP % b);
                                }
                                HalfB reqB{}; reqB.cS_hi = acc_cS_hi; reqB.cP_lo = n_cP;
                                for (int i = 0; i < n_ovf; ++i) reqB.lhs_p_lo[ovf_pos[i]] = req_lhs[ovf_pos[i]];
                                targetsB.insert(packB(reqB));
                            }
                            return;
                        }
                        S_mid[k + 1] = s_next;
                        for (int cplo = 0; cplo <= 1; ++cplo) {
                            int sumP = P_mid[k] + S_mid[k] + cplo;
                            uint16_t n_cP = uint16_t(acc_cP_lo | (cplo ? (1u << k) : 0u));
                            if (ovf[k] == 0) {
                                if (sumP / b != ((a.cP_hi >> k) & 1)) continue;
                                int p_next = sumP % b;
                                if (u == 0 && p_next == 0) continue;
                                P_mid[k + 1] = p_next; req_lhs[k] = 0;
                                self(self, k + 1, acc_cS_hi, n_cP);
                            } else {
                                int cout_k = sumP / b;
                                int p_next = (u == 0) ? cout_k : (a.rem_msb[k] + cout_k);
                                if (p_next < (u == 0 ? 1 : 0) || p_next >= b || (u == 0 && p_next != 1)) continue;
                                P_mid[k + 1] = p_next; req_lhs[k] = int8_t(sumP % b);
                                self(self, k + 1, acc_cS_hi, n_cP);
                            }
                        }
                    };
                    step_mid(step_mid, 0, 0, 0);
                }
            }
        }
    }

    // Exact synchronous witness search (called ONLY when a seam target in B is actually hit!)
    bool reconstruct_exact_hit(int max_sync_depth) {
        HalfA initA{};
        HalfB initB{};
        for (int t = 0; t < p1; ++t) {
            if (cR[t]) initB.cS_hi |= uint16_t(1u << t);
            if (1 - cR[t]) initB.cP_lo |= uint16_t(1u << t);
            if (ovf[t] == 1) initB.lhs_p_lo[t] = int8_t(cR[t] * (b - 1));
        }
        std::vector<WitA> arenaA = {{packA(initA), -1, {0}, {0}}};
        std::vector<WitB> arenaB = {{packB(initB), -1, {0}, {0}}};
        std::vector<int> layA = {0}, layB = {0};

        for (int u = 1; u <= max_sync_depth; ++u) {
            FlatHashSet128 visA_u; visA_u.init_capacity(std::max<size_t>(1024, layA.size() * 8));
            std::vector<u128> dummyA;
            std::vector<WitA> nxtA;
            for (int ia : layA) expandA_fast(arenaA[ia].pk, u - 1, visA_u, dummyA, &nxtA, ia);
            if (nxtA.empty()) return false;

            FlatHashSet128 visB_u; visB_u.init_capacity(std::max<size_t>(1024, layB.size() * 8));
            std::vector<u128> dummyB;
            std::vector<WitB> nxtB;
            for (int ib : layB) expandB_fast(arenaB[ib].pk, 50000000ULL, visB_u, dummyB, &nxtB, ib);
            if (nxtB.empty()) return false;

            struct U128Hash { size_t operator()(u128 x) const { return size_t(FlatHashSet128::hash128(x)); } };
            layA.clear();
            std::unordered_map<u128, int, U128Hash> mapA_u; mapA_u.reserve(nxtA.size() * 2);
            for (const auto& w : nxtA) { int id = int(arenaA.size()); arenaA.push_back(w); layA.push_back(id); mapA_u[w.pk] = id; }

            layB.clear();
            std::unordered_map<u128, int, U128Hash> mapB_u; mapB_u.reserve(nxtB.size() * 2);
            for (const auto& w : nxtB) { int id = int(arenaB.size()); arenaB.push_back(w); layB.push_back(id); mapB_u[w.pk] = id; }

            auto build_oc = [&](int idA, int idB, bool odd, const int* P_mid, const int* S_mid) {
                int m = 2 * u + (odd ? 1 : 0);
                OuterCycle oc{b, p1, m, cR, ovf, std::vector<std::vector<int>>(p1, std::vector<int>(m)), std::vector<std::vector<int>>(p1, std::vector<int>(m))};
                if (odd) for (int t = 0; t < p1; ++t) { oc.P[t][u] = P_mid[t]; oc.S[t][u] = S_mid[t]; }
                int cA = idA, cB = idB;
                for (int r = u - 1; r >= 0; --r) {
                    for (int t = 0; t < p1; ++t) {
                        oc.P[t][r] = arenaA[cA].P_hi[t]; oc.S[t][m - 1 - r] = arenaA[cA].S_lo[t];
                        oc.P[t][m - 1 - r] = arenaB[cB].P_lo[t]; oc.S[t][r] = arenaB[cB].S_hi[t];
                    }
                    cA = arenaA[cA].parent; cB = arenaB[cB].parent;
                }
                return oc;
            };

            // Check even seam on layer u
            for (int idB : layB) {
                HalfB bs; unpackB(arenaB[idB].pk, bs);
                HalfA reqA{}; reqA.cS_lo = bs.cS_hi; reqA.cP_hi = uint16_t(bs.cP_lo & non_ovf_mask);
                bool ok = true;
                for (int i = 0; i < n_ovf; ++i) {
                    int t = ovf_pos[i];
                    int rem = int(bs.lhs_p_lo[t]) - int((bs.cP_lo >> t) & 1);
                    if (rem < -1 || rem > b - 1) { ok = false; break; }
                    reqA.rem_msb[t] = int8_t(rem);
                }
                if (!ok) continue;
                auto it = mapA_u.find(packA(reqA));
                if (it != mapA_u.end()) {
                    OuterCycle cand = build_oc(it->second, idB, false, nullptr, nullptr);
                    if (verify_outer_exact(cand)) { solution = std::move(cand); return true; }
                }
            }

            // Check odd seam on layer u
            int P_mid[MAXP], S_mid[MAXP];
            int8_t req_lhs[MAXP] = {0};
            for (int idA : layA) {
                HalfA a; unpackA(arenaA[idA].pk, a);
                int p0_min = (ovf[p1 - 1] == 1) ? std::max(0, int(a.rem_msb[p1 - 1])) : 0;
                int p0_max = (ovf[p1 - 1] == 1) ? std::min(b - 1, int(a.rem_msb[p1 - 1]) + 1) : (b - 1);
                for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
                    P_mid[0] = pm0;
                    for (int sm0 = 0; sm0 < b; ++sm0) {
                        S_mid[0] = sm0;
                        auto step_mid = [&](auto& self, int k, uint16_t acc_cS_hi, uint16_t acc_cP_lo) -> bool {
                            int sumS = S_mid[k] + P_mid[k] + ((a.cS_lo >> k) & 1);
                            if (sumS / b > 1) return false;
                            if (sumS / b) acc_cS_hi |= uint16_t(1u << k);
                            int s_next = sumS % b;
                            if (k == p1 - 1) {
                                if (s_next != S_mid[0]) return false;
                                for (int cplo = 0; cplo <= 1; ++cplo) {
                                    int sumP = P_mid[k] + S_mid[k] + cplo;
                                    uint16_t n_cP = uint16_t(acc_cP_lo | (cplo ? (1u << k) : 0u));
                                    if (ovf[k] == 0) {
                                        if (sumP % b != P_mid[0] || sumP / b != ((a.cP_hi >> k) & 1)) continue;
                                        req_lhs[k] = 0;
                                    } else {
                                        if (sumP / b != P_mid[0] - a.rem_msb[k]) continue;
                                        req_lhs[k] = int8_t(sumP % b);
                                    }
                                    HalfB reqB{}; reqB.cS_hi = acc_cS_hi; reqB.cP_lo = n_cP;
                                    for (int i = 0; i < n_ovf; ++i) reqB.lhs_p_lo[ovf_pos[i]] = req_lhs[ovf_pos[i]];
                                    auto it = mapB_u.find(packB(reqB));
                                    if (it != mapB_u.end()) {
                                        OuterCycle cand = build_oc(idA, it->second, true, P_mid, S_mid);
                                        if (verify_outer_exact(cand)) { solution = std::move(cand); return true; }
                                    }
                                }
                                return false;
                            }
                            S_mid[k + 1] = s_next;
                            for (int cplo = 0; cplo <= 1; ++cplo) {
                                int sumP = P_mid[k] + S_mid[k] + cplo;
                                uint16_t n_cP = uint16_t(acc_cP_lo | (cplo ? (1u << k) : 0u));
                                if (ovf[k] == 0) {
                                    if (sumP / b != ((a.cP_hi >> k) & 1)) continue;
                                    P_mid[k + 1] = sumP % b; req_lhs[k] = 0;
                                    if (self(self, k + 1, acc_cS_hi, n_cP)) return true;
                                } else {
                                    int p_next = a.rem_msb[k] + sumP / b;
                                    if (p_next < 0 || p_next >= b) continue;
                                    P_mid[k + 1] = p_next; req_lhs[k] = int8_t(sumP % b);
                                    if (self(self, k + 1, acc_cS_hi, n_cP)) return true;
                                }
                            }
                            return false;
                        };
                        if (step_mid(step_mid, 0, 0, 0)) return true;
                    }
                }
            }
        }
        return false;
    }

    int solve(uint64_t max_half_b, int max_sync_depth, uint64_t& out_sizeA, uint64_t& out_sizeB, int& out_deadA) {
        init_meta();
        if (n_ovf > 12) return -1;
        HalfA initA{};
        HalfB initB{};
        for (int t = 0; t < p1; ++t) {
            if (cR[t]) initB.cS_hi |= uint16_t(1u << t);
            if (1 - cR[t]) initB.cP_lo |= uint16_t(1u << t);
            if (ovf[t] == 1) initB.lhs_p_lo[t] = int8_t(cR[t] * (b - 1));
        }

        // Check u = 0 (m = 1)
        {
            FlatHashSet128 t0; t0.init_capacity(2048);
            build_seam_targets_B({packA(initA)}, 0, t0);
            if (t0.contains(packB(initB))) {
                int P_mid[MAXP], S_mid[MAXP];
                int p0_min = 1, p0_max = (ovf[p1 - 1] == 1) ? 1 : (b - 1);
                for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
                    P_mid[0] = pm0;
                    for (int sm0 = 0; sm0 < b; ++sm0) {
                        S_mid[0] = sm0;
                        bool ok = true;
                        for (int k = 0; k < p1; ++k) {
                            int sumS = S_mid[k] + P_mid[k];
                            if (sumS / b != cR[k]) { ok = false; break; }
                            int sn = sumS % b;
                            int sumP = P_mid[k] + S_mid[k] + (1 - cR[k]);
                            if (k == p1 - 1) {
                                if (sn != S_mid[0]) { ok = false; break; }
                                if (ovf[k] == 0) { if (sumP % b != P_mid[0] || sumP / b != 0) ok = false; }
                                else { if (sumP % b != cR[k] * (b - 1) || sumP / b != P_mid[0]) ok = false; }
                            } else {
                                S_mid[k + 1] = sn;
                                if (ovf[k] == 0) { if (sumP / b != 0 || sumP % b == 0) { ok = false; break; } P_mid[k + 1] = sumP % b; }
                                else { if (sumP % b != cR[k] * (b - 1) || sumP / b != 1) { ok = false; break; } P_mid[k + 1] = 1; }
                            }
                        }
                        if (ok) {
                            OuterCycle cand{b, p1, 1, cR, ovf, std::vector<std::vector<int>>(p1, std::vector<int>(1)), std::vector<std::vector<int>>(p1, std::vector<int>(1))};
                            for (int t = 0; t < p1; ++t) { cand.P[t][0] = P_mid[t]; cand.S[t][0] = S_mid[t]; }
                            if (verify_outer_exact(cand)) { solution = std::move(cand); out_sizeA = 1; out_sizeB = 1; out_deadA = -1; return 1; }
                        }
                    }
                }
            }
        }

        // Step 1: Build complete reachable Half-A set allA AND detect finite death depth `deadA`!
        FlatHashSet128 visA; visA.init_capacity(1000000);
        std::vector<u128> allA;
        expandA_fast(packA(initA), 0, visA, allA, nullptr, -1);
        if (allA.empty()) { out_sizeA = 0; out_sizeB = 1; out_deadA = 1; return 0; }
        for (size_t h = 0; h < allA.size(); ++h) {
            if (allA.size() >= 950000) return -1;
            expandA_fast(allA[h], 1, visA, allA, nullptr, -1);
        }
        out_sizeA = allA.size();

        // Check if A_u dies at finite depth u <= 200!
        out_deadA = -1;
        {
            FlatHashSet128 curA_set; curA_set.init_capacity(std::max<size_t>(1024, allA.size() * 2));
            std::vector<u128> curA;
            expandA_fast(packA(initA), 0, curA_set, curA, nullptr, -1);
            for (int u = 1; u <= 200; ++u) {
                FlatHashSet128 nxtA_set; nxtA_set.init_capacity(std::max<size_t>(1024, allA.size() * 2));
                std::vector<u128> nxtA;
                for (u128 pk : curA) expandA_fast(pk, 1, nxtA_set, nxtA, nullptr, -1);
                if (nxtA.empty()) { out_deadA = u + 1; break; }
                curA.swap(nxtA);
            }
        }

        // Step 2: Precompute ALL possible seam-compatible target keys in Half-B from allA!
        FlatHashSet128 targetsB; targetsB.init_capacity(std::max<size_t>(4096, allA.size() * 256));
        build_seam_targets_B(allA, 1, targetsB);

        // Step 3: Zero-allocation 128-bit FlatHashSet BFS on Half-B (stopping early at u == deadA - 1 if deadA > 0)!
        FlatHashSet128 visB; visB.init_capacity(max_half_b);
        std::vector<u128> curB, nxtB;
        expandB_fast(packB(initB), max_half_b, visB, curB, nullptr, -1);
        bool candidate_seam_hit = false;
        int max_u_B = (out_deadA > 0) ? (out_deadA - 1) : 100000000;

        for (int u = 1; !curB.empty() && u <= max_u_B; ++u) {
            for (u128 pkB : curB) {
                if (targetsB.contains(pkB)) { candidate_seam_hit = true; break; }
            }
            if (candidate_seam_hit || u == max_u_B) break;
            if (visB.count >= max_half_b) { out_sizeB = visB.count; return -1; }
            nxtB.clear();
            for (u128 pkB : curB) {
                expandB_fast(pkB, max_half_b, visB, nxtB, nullptr, -1);
                if (visB.count >= max_half_b) { out_sizeB = visB.count; return -1; }
            }
            curB.swap(nxtB);
        }
        out_sizeB = visB.count;

        if (!candidate_seam_hit) {
            return 0; // UNCONDITIONALLY PROVED IMPOSSIBLE FOR ALL m IN [1, inf)!!
        }

        // Step 4: Candidate seam hit in targetsB -> run exact synchronous layer-by-layer witness search!
        int sync_cap = (out_deadA > 0) ? (out_deadA - 1) : max_sync_depth;
        if (reconstruct_exact_hit(sync_cap)) return 1;
        if (out_deadA > 0) return 0;
        return -1;
    }
};

struct FlatCenter128 {
    int b = 10, p2 = 0, delta = 0, ovf_tot = 0;
    int cR[28] = {0}, ovf[28] = {0};
    int wL0 = 0, wR0 = 0;
    struct Unpacked { uint32_t c_lo = 0, c_hi = 0; uint8_t pend[14] = {0}; uint8_t sig_hist[7] = {0}; };

    inline u128 pack(const Unpacked& s) const {
        int c_bits = (b <= 10) ? 24 : 20;
        int p_bits = (b <= 10) ? 40 : 52;
        uint64_t p_val = 0;
        for (int i = 0; i < ovf_tot; ++i) p_val = p_val * uint64_t(b) + s.pend[i];
        uint64_t h_val = 0;
        uint64_t sbase = uint64_t(2 * b - 1);
        for (int i = 0; i < delta; ++i) h_val = h_val * sbase + s.sig_hist[i];
        return u128(s.c_lo) | (u128(s.c_hi) << c_bits) | (u128(p_val) << (2 * c_bits)) | (u128(h_val) << (2 * c_bits + p_bits));
    }
    inline void unpack(u128 v, Unpacked& s) const {
        s = Unpacked{};
        int c_bits = (b <= 10) ? 24 : 20;
        int p_bits = (b <= 10) ? 40 : 52;
        uint32_t cmask = (1u << c_bits) - 1u;
        s.c_lo = uint32_t(v) & cmask;
        s.c_hi = uint32_t(v >> c_bits) & cmask;
        uint64_t p_val = uint64_t((v >> (2 * c_bits)) & ((u128(1) << p_bits) - 1));
        for (int i = ovf_tot - 1; i >= 0; --i) { s.pend[i] = uint8_t(p_val % uint64_t(b)); p_val /= uint64_t(b); }
        uint64_t h_val = uint64_t(v >> (2 * c_bits + p_bits));
        uint64_t sbase = uint64_t(2 * b - 1);
        for (int i = delta - 1; i >= 0; --i) { s.sig_hist[i] = uint8_t(h_val % sbase); h_val /= sbase; }
    }
    inline bool has_valid_seam(const Unpacked& st, int u) const {
        auto check_inner = [&](bool odd, int mid_v) -> bool {
            uint8_t mid[16], nxt[16];
            int len = odd ? 1 : 0;
            if (odd) mid[0] = uint8_t(mid_v);
            int pidx = 0;
            for (int t = 0; t < p2; ++t) {
                int c = (st.c_lo >> t) & 1;
                for (int j = 0; j < len; ++j) {
                    int s = int(mid[len - 1 - j]) + int(mid[j]) + c;
                    nxt[len - 1 - j] = uint8_t(s % b); c = s / b;
                }
                if (c != int((st.c_hi >> t) & 1u)) return false;
                if (ovf[t] == 1) {
                    for (int j = len; j >= 1; --j) mid[j] = nxt[j - 1];
                    mid[0] = st.pend[pidx++]; len++;
                } else {
                    for (int j = 0; j < len; ++j) mid[j] = nxt[j];
                }
            }
            if (odd && mid[delta] != mid_v) return false;
            if (u >= delta) {
                for (int i = 0; i < delta; ++i) if (int(mid[i]) + int(mid[len - 1 - i]) != int(st.sig_hist[i])) return false;
            } else {
                int w_need = delta - u;
                for (int i = 0; i < w_need; ++i) if (mid[i] != wL0 || mid[len - 1 - i] != wR0) return false;
                for (int i = 0; i < u; ++i) if (int(mid[w_need + i]) + int(mid[len - 1 - (w_need + i)]) != int(st.sig_hist[w_need + i])) return false;
            }
            return true;
        };
        if (u >= 1 && check_inner(false, 0)) return true;
        for (int mv = 0; mv < b; ++mv) if (check_inner(true, mv)) return true;
        return false;
    }
    bool is_impossible(uint64_t max_states, uint64_t& out_visited) {
        ovf_tot = 0;
        for (int t = 0; t < p2; ++t) ovf_tot += ovf[t];
        delta = ovf_tot / 2;
        int max_p2 = (b <= 10) ? 24 : 20;
        if (delta < 1 || delta > 6 || ovf_tot > 12 || p2 > max_p2 || b > 20) return false;
        wL0 = cR[p2 - 1] * (b - 1); wR0 = (1 - cR[p2 - 1]) * (b - 1);
        Unpacked init{};
        int pc = 0;
        for (int t = 0; t < p2; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) init.pend[pc++] = uint8_t(cR[t] * (b - 1));
        }
        if (has_valid_seam(init, 0)) { out_visited = 1; return false; }
        FlatHashSet128 vis; vis.init_capacity(max_states);
        std::vector<u128> cur_q = {pack(init)}, next_q;
        int u = 0;
        while (!cur_q.empty()) {
            next_q.clear();
            for (u128 pk_cur : cur_q) {
                if (vis.count >= max_states) { out_visited = vis.count; return false; }
                Unpacked cur; unpack(pk_cur, cur);
                int req = (u >= delta) ? cur.sig_hist[0] : -1;
                for (int sig0 = 0; sig0 <= 2 * b - 2; ++sig0) {
                    Unpacked nxt = cur;
                    for (int i = 0; i < delta - 1; ++i) nxt.sig_hist[i] = cur.sig_hist[i + 1];
                    nxt.sig_hist[delta - 1] = uint8_t(sig0);
                    auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, Unpacked st) -> bool {
                        if (t == p2) {
                            if (u < delta) { if (cL != wL0 || cRd != wR0) return false; }
                            else { if (cL + cRd != req) return false; }
                            u128 pk = pack(st);
                            if (u + 1 >= delta && !vis.insert(pk)) return false;
                            if (has_valid_seam(st, u + 1)) return true;
                            next_q.push_back(pk);
                            return false;
                        }
                        int sig = (t == 0) ? sig0 : (cL + cRd);
                        int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                        int slo = sig + clo, nR = slo % b;
                        if (slo / b) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);
                        for (int cn = 0; cn <= 1; ++cn) {
                            int Lt = sig + cn - b * chi;
                            if (Lt < 0 || Lt >= b) continue;
                            Unpacked st2 = st;
                            if (cn) st2.c_hi |= (1u << t); else st2.c_hi &= ~(1u << t);
                            int nL, np = pidx;
                            if (ovf[t] == 0) nL = Lt;
                            else { nL = st2.pend[pidx]; st2.pend[pidx] = uint8_t(Lt); np++; }
                            if (self(self, t + 1, nL, nR, np, st2)) return true;
                            if (vis.count >= max_states) return false;
                        }
                        return false;
                    };
                    if (step_t(step_t, 0, 0, 0, 0, nxt)) { out_visited = vis.count; return false; }
                    if (vis.count >= max_states) { out_visited = vis.count; return false; }
                }
            }
            cur_q.swap(next_q); ++u;
        }
        out_visited = vis.count;
        return true;
    }
};

static std::string fmt_digits(const std::vector<int>& v, int b) {
    std::string s;
    for (size_t i = 0; i < v.size(); ++i) {
        if (b <= 10) s.push_back(char('0' + v[i]));
        else { if (i) s += ":"; s += std::to_string(v[i]); }
    }
    return s;
}

int main(int argc, char** argv) {
    std::string sig_file;
    int base = 10;
    unsigned threads = std::max(1u, std::thread::hardware_concurrency());
    uint64_t half_max = 40000000ULL;
    uint64_t center_max = 50000000ULL;
    int sync_depth = 300;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--sig-file" && i + 1 < argc) sig_file = argv[++i];
        else if (a == "--base" && i + 1 < argc) base = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = unsigned(std::max(1, std::atoi(argv[++i])));
        else if (a == "--half-max" && i + 1 < argc) half_max = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--center-max" && i + 1 < argc) center_max = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--sync-depth" && i + 1 < argc) sync_depth = std::atoi(argv[++i]);
    }
    if (sig_file.empty()) {
        std::cerr << "Usage: " << argv[0] << " --sig-file FILE [--base B] [--threads T] [--half-max N] [--center-max N]\n";
        return 1;
    }
    struct Sig { int p1; std::vector<int> cR, ovf; };
    std::vector<Sig> sigs;
    std::ifstream in(sig_file);
    auto parse_b = [](const std::string& line, const std::string& key) {
        std::vector<int> v;
        auto pos = line.find(key);
        if (pos == std::string::npos) return v;
        auto l = line.find('{', pos), r = line.find('}', pos);
        if (l == std::string::npos || r == std::string::npos || r <= l) return v;
        std::stringstream ss(line.substr(l + 1, r - l - 1));
        std::string tok;
        while (std::getline(ss, tok, ',')) if (!tok.empty()) v.push_back(std::atoi(tok.c_str()));
        return v;
    };
    std::string line;
    while (std::getline(in, line)) {
        auto cr = parse_b(line, "cR="), ov = parse_b(line, "ovf=");
        if (!cr.empty() && cr.size() == ov.size()) sigs.push_back({int(cr.size()), cr, ov});
    }

    std::cout << "=== Factored 128-Bit Outer + Flat128 Center Prover | base=" << base << " | sigs=" << sigs.size()
              << " | threads=" << threads << " | half_max=" << half_max << " | center_max=" << center_max << " ===\n" << std::flush;

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<size_t> idx{0};
    std::atomic<int> k_outer{0}, k_center{0}, k_outer_hits_killed{0}, k_full_hits{0}, k_open{0};
    std::mutex mtx;

    auto worker = [&]() {
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= sigs.size()) return;
            auto ts = std::chrono::steady_clock::now();
            FactoredOuterProver64 fop;
            fop.b = base; fop.p1 = sigs[i].p1; fop.cR = sigs[i].cR; fop.ovf = sigs[i].ovf;
            uint64_t szA = 0, szB = 0; int deadA = -1;
            int ores = fop.solve(half_max, sync_depth, szA, szB, deadA);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();

            if (ores == 0) {
                k_outer.fetch_add(1);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "  [OUTER IMPOSSIBLE] sig#" << i << " | |A|=" << szA << " |B|=" << szB
                          << " deadA=" << deadA << " | " << std::fixed << std::setprecision(2) << el << "s\n" << std::flush;
                continue;
            }

            int p1 = sigs[i].p1;
            int ovf_sum = 0;
            for (int x : sigs[i].ovf) ovf_sum += x;
            int p2 = (ovf_sum % 2 == 0) ? p1 : (2 * p1);
            bool all_center_dead = true;
            uint64_t tot_cvis = 0;
            for (int rot = 0; rot < p1; ++rot) {
                FlatCenter128 fc; fc.b = base; fc.p2 = p2;
                for (int t = 0; t < p2; ++t) { fc.cR[t] = sigs[i].cR[(t + rot) % p1]; fc.ovf[t] = sigs[i].ovf[(t + rot) % p1]; }
                uint64_t cvis = 0;
                if (!fc.is_impossible(center_max, cvis)) { all_center_dead = false; tot_cvis += cvis; break; }
                tot_cvis += cvis;
            }
            double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();

            if (ores == 1) {
                if (all_center_dead) {
                    k_outer_hits_killed.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [OUTER HIT -> CENTER IMPOSSIBLE] sig#" << i << " p1=" << p1
                              << " m=" << fop.solution.m
                              << " | P0=" << fmt_digits(fop.solution.P[0], base)
                              << " | S0=" << fmt_digits(fop.solution.S[0], base)
                              << " | center_states=" << tot_cvis << " (" << std::fixed << std::setprecision(2) << el2 << "s)\n" << std::flush;
                } else {
                    k_full_hits.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [CANDIDATE FULL HIT!!] sig#" << i << " p1=" << p1
                              << " m=" << fop.solution.m
                              << " | P0=" << fmt_digits(fop.solution.P[0], base)
                              << " | S0=" << fmt_digits(fop.solution.S[0], base) << "\n" << std::flush;
                }
            } else {
                if (all_center_dead) {
                    k_center.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [CENTER IMPOSSIBLE] sig#" << i << " | center_states=" << tot_cvis
                              << " (" << std::fixed << std::setprecision(2) << el2 << "s)\n" << std::flush;
                } else {
                    k_open.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [STILL OPEN] sig#" << i << " p1=" << p1 << " | |A|=" << szA << " |B|=" << szB
                              << " deadA=" << deadA << " cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                    std::cout << "}\n" << std::flush;
                }
            }
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Factored Prover Summary | base=" << base << " | tested=" << sigs.size()
              << " | outer_inf=" << k_outer.load()
              << " | center_inf=" << k_center.load()
              << " | outer_hits_center_dead=" << k_outer_hits_killed.load()
              << " | full_hits=" << k_full_hits.load()
              << " | open=" << k_open.load()
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
    return 0;
}
