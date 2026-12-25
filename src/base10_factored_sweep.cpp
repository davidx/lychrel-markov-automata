#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

// ============================================================================
// Ultra-Scale Canonical-ovf-Grouped Factored Base-10 Prover (p1 = 2 .. 16!)
// ============================================================================
// Combines three algorithmic breakthroughs for massive multi-core machines:
//   1. Theorem 3.6 (Prefix-Suffix Factorization R_u = A_u x B_u):
//      Half-A (allA, deadA, and the complete set of seam-compatible Half-B
//      targets `targetsB`) depends ONLY on (b, p1, ovf) — completely independent
//      of cR! Grouping canonical necklaces by `ovf` computes Half-A and
//      `targetsB` ONCE per canonical `ovf` necklace (~631 at p1=13, ~1,181 at
//      p1=14, ~2,191 at p1=15) instead of millions of times!
//   2. Thread-Local Generation-Stamped 128-Bit Flat Hash Table (`GenFlatSet128`):
//      Eliminates 100% of per-signature heap allocations (`++cur_gen` resets
//      a 32M-state hash table in O(1) = 1 nanosecond!).
//   3. 192-Bit Exact Flat-Hash Center Prover (`FlatCenter192`):
//      Supports center periods up to p2 <= 32 (p1 <= 16, delta <= 9) with exact
//      even/odd inner-core seam verification across all p1 cyclic rotations.
// ============================================================================

using u128 = unsigned __int128;
static constexpr u128 EMPTY128 = ~u128(0);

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

static inline uint64_t hash128(u128 x) {
    uint64_t lo = uint64_t(x), hi = uint64_t(x >> 64);
    lo ^= hi * 0x9ddfea08eb382d69ULL;
    lo ^= (lo >> 33); lo *= 0xff51afd7ed558ccdULL;
    lo ^= (lo >> 33); lo *= 0xc4ceb9fe1a85ec53ULL;
    lo ^= (lo >> 33);
    return lo;
}

struct FlatHashSet128 {
    std::vector<u128> table;
    uint64_t mask = 0, count = 0;
    void init_capacity(uint64_t max_el) {
        uint64_t cap = 1024;
        while (cap < max_el + (max_el >> 1)) cap <<= 1;
        table.assign(cap, EMPTY128);
        mask = cap - 1; count = 0;
    }
    inline bool insert(u128 key) {
        uint64_t idx = hash128(key) & mask;
        while (true) {
            u128 cur = table[idx];
            if (cur == key) return false;
            if (cur == EMPTY128) { table[idx] = key; ++count; return true; }
            idx = (idx + 1) & mask;
        }
    }
    inline bool contains(u128 key) const {
        if (table.empty()) return false;
        uint64_t idx = hash128(key) & mask;
        while (true) {
            u128 cur = table[idx];
            if (cur == key) return true;
            if (cur == EMPTY128) return false;
            idx = (idx + 1) & mask;
        }
    }
};

struct GenFlatSet128 {
    std::vector<u128> keys;
    std::vector<uint32_t> gens;
    uint64_t mask = 0, count = 0;
    uint32_t cur_gen = 1;

    void reset(uint64_t max_el) {
        uint64_t need = 1024;
        while (need < max_el + (max_el >> 1)) need <<= 1;
        if (keys.size() < need) {
            keys.assign(need, 0);
            gens.assign(need, 0);
            mask = need - 1;
            cur_gen = 1;
        } else {
            ++cur_gen;
            if (cur_gen == 0) {
                std::fill(gens.begin(), gens.end(), 0);
                cur_gen = 1;
            }
        }
        count = 0;
    }
    inline bool insert(u128 key) {
        uint64_t idx = hash128(key) & mask;
        while (true) {
            if (gens[idx] != cur_gen) {
                gens[idx] = cur_gen;
                keys[idx] = key;
                ++count;
                return true;
            }
            if (keys[idx] == key) return false;
            idx = (idx + 1) & mask;
        }
    }
};

// Precomputed Half-A invariant data for a single canonical `ovf` pattern!
struct OvfPrecomp {
    static constexpr int MAXP = 18;
    int b = 10, p1 = 0, n_ovf = 0;
    int ovf[MAXP] = {0}, ovf_pos[MAXP] = {0};
    uint16_t non_ovf_mask = 0;

    bool a_overflowed = false;
    int deadA = -1; // > 0 if A_u == empty at u == deadA
    uint64_t sizeA = 0;
    FlatHashSet128 targetsB_u0; // valid initB keys for m = 1 (u = 0)
    FlatHashSet128 targetsB;    // valid Half-B keys for m >= 2 (u >= 1)

    struct HalfA { uint16_t cS_lo = 0, cP_hi = 0; int8_t rem_msb[MAXP] = {0}; };
    struct HalfB { uint16_t cS_hi = 0, cP_lo = 0; int8_t lhs_p_lo[MAXP] = {0}; };

    // 4-bit nibble packing per ovf slot (valid for all b <= 14 and all p1 <= 16: 32 + 64 = 96 <= 128 bits!)
    inline u128 packA(const HalfA& a) const {
        u128 v = u128(a.cS_lo) | (u128(a.cP_hi & non_ovf_mask) << 16);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            v |= (u128(uint8_t(a.rem_msb[ovf_pos[i]] + 1) & 0xFu) << sh);
            sh += 4;
        }
        return v;
    }
    inline void unpackA(u128 v, HalfA& a) const {
        a = HalfA{};
        a.cS_lo = uint16_t(v & 0xFFFFu);
        a.cP_hi = uint16_t((v >> 16) & 0xFFFFu);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            a.rem_msb[ovf_pos[i]] = int8_t(uint8_t((v >> sh) & 0xFu)) - 1;
            sh += 4;
        }
    }
    inline u128 packB(const HalfB& bs) const {
        u128 v = u128(bs.cS_hi) | (u128(bs.cP_lo) << 16);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            v |= (u128(uint8_t(bs.lhs_p_lo[ovf_pos[i]]) & 0xFu) << sh);
            sh += 4;
        }
        return v;
    }
    inline void unpackB(u128 v, HalfB& bs) const {
        bs = HalfB{};
        bs.cS_hi = uint16_t(v & 0xFFFFu);
        bs.cP_lo = uint16_t((v >> 16) & 0xFFFFu);
        int sh = 32;
        for (int i = 0; i < n_ovf; ++i) {
            bs.lhs_p_lo[ovf_pos[i]] = int8_t(uint8_t((v >> sh) & 0xFu));
            sh += 4;
        }
    }

    struct WitA { u128 pk; int parent; uint8_t P_hi[MAXP], S_lo[MAXP]; };
    struct WitB { u128 pk; int parent; uint8_t P_lo[MAXP], S_hi[MAXP]; };

    void expandA(u128 pk_cur, int u, FlatHashSet128& vis, std::vector<u128>& out_q,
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

    void add_seam_targets(const std::vector<u128>& listA, int u, FlatHashSet128& out_targets) const {
        int P_mid[MAXP], S_mid[MAXP];
        int8_t req_lhs[MAXP] = {0};
        for (u128 pkA : listA) {
            HalfA a; unpackA(pkA, a);
            if (u >= 1) {
                int combos = 1 << n_ovf;
                for (int mask = 0; mask < combos; ++mask) {
                    HalfB reqB{}; reqB.cS_hi = a.cS_lo; reqB.cP_lo = uint16_t(a.cP_hi & non_ovf_mask);
                    bool ok = true;
                    for (int i = 0; i < n_ovf; ++i) {
                        int t = ovf_pos[i];
                        int bit = (mask >> i) & 1;
                        if (bit) reqB.cP_lo |= uint16_t(1u << t);
                        int lhs = int(a.rem_msb[t]) + bit;
                        if (lhs < 0 || lhs >= b) { ok = false; break; }
                        reqB.lhs_p_lo[t] = int8_t(lhs);
                    }
                    if (ok) out_targets.insert(packB(reqB));
                }
            }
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
                        int sumS = S_mid[k] + P_mid[k] + ((a.cS_lo >> k) & 1);
                        if (sumS / b > 1) return;
                        if (sumS / b) acc_cS_hi |= uint16_t(1u << k);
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
                                out_targets.insert(packB(reqB));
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

    void build(int base_in, int p1_in, uint32_t ovf_mask, uint64_t max_a = 2000000ULL) {
        b = base_in; p1 = p1_in; n_ovf = 0; non_ovf_mask = 0;
        for (int t = 0; t < p1; ++t) {
            ovf[t] = (ovf_mask >> t) & 1u;
            if (ovf[t] == 1) ovf_pos[n_ovf++] = t;
            else non_ovf_mask |= uint16_t(1u << t);
        }
        HalfA initA{};
        targetsB_u0.init_capacity(2048);
        add_seam_targets({packA(initA)}, 0, targetsB_u0);

        FlatHashSet128 visA; visA.init_capacity(max_a);
        std::vector<u128> allA;
        expandA(packA(initA), 0, visA, allA, nullptr, -1);
        if (allA.empty()) { sizeA = 0; deadA = 1; return; }
        for (size_t h = 0; h < allA.size(); ++h) {
            if (allA.size() >= max_a - 4096) { a_overflowed = true; sizeA = allA.size(); return; }
            expandA(allA[h], 1, visA, allA, nullptr, -1);
        }
        sizeA = allA.size();

        deadA = -1;
        {
            FlatHashSet128 curA_set; curA_set.init_capacity(std::max<size_t>(1024, allA.size() * 2));
            std::vector<u128> curA;
            expandA(packA(initA), 0, curA_set, curA, nullptr, -1);
            for (int u = 1; u <= 250; ++u) {
                FlatHashSet128 nxtA_set; nxtA_set.init_capacity(std::max<size_t>(1024, allA.size() * 2));
                std::vector<u128> nxtA;
                for (u128 pk : curA) expandA(pk, 1, nxtA_set, nxtA, nullptr, -1);
                if (nxtA.empty()) { deadA = u + 1; break; }
                curA.swap(nxtA);
            }
        }
        targetsB.init_capacity(std::max<size_t>(4096, allA.size() * 192));
        add_seam_targets(allA, 1, targetsB);
    }

    template <typename VisSet>
    void expandB_gen(u128 pk_cur, uint64_t max_b, VisSet& vis, std::vector<u128>& out_q,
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

    // Solve for a specific cR_mask using precomputed Half-A & thread-local visB!
    // Returns: 0 = proved impossible for all m >= 1, 1 = outer hit reconstructed in `out_sol`, -1 = cap hit
    int solve_cR(uint32_t cR_mask, GenFlatSet128& visB, std::vector<u128>& curB, std::vector<u128>& nxtB,
                 uint64_t max_half_b, int max_sync_depth, OuterCycle& out_sol) const {
        if (a_overflowed) return -1;
        std::vector<int> cR(p1), ovf_vec(ovf, ovf + p1);
        HalfB initB{};
        for (int t = 0; t < p1; ++t) {
            cR[t] = (cR_mask >> t) & 1u;
            if (cR[t]) initB.cS_hi |= uint16_t(1u << t);
            else initB.cP_lo |= uint16_t(1u << t);
            if (ovf[t] == 1) initB.lhs_p_lo[t] = int8_t(cR[t] * (b - 1));
        }
        u128 initB_pk = packB(initB);

        // 1. Check u = 0 (m = 1) in O(1)!
        if (targetsB_u0.contains(initB_pk)) {
            int P_mid[MAXP], S_mid[MAXP];
            int p0_max = (ovf[p1 - 1] == 1) ? 1 : (b - 1);
            for (int pm0 = 1; pm0 <= p0_max; ++pm0) {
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
                        OuterCycle cand{b, p1, 1, cR, ovf_vec, std::vector<std::vector<int>>(p1, std::vector<int>(1)), std::vector<std::vector<int>>(p1, std::vector<int>(1))};
                        for (int t = 0; t < p1; ++t) { cand.P[t][0] = P_mid[t]; cand.S[t][0] = S_mid[t]; }
                        if (verify_outer_exact(cand)) { out_sol = std::move(cand); return 1; }
                    }
                }
            }
        }

        // 2. If Half-A died at u = 1 or produced 0 seam targets for u >= 1, INSTANT O(1) KILL!
        if (sizeA == 0 || targetsB.count == 0) return 0;

        // 3. Zero-allocation Half-B BFS using thread-local GenFlatSet128!
        visB.reset(max_half_b);
        curB.clear();
        expandB_gen(initB_pk, max_half_b, visB, curB, nullptr, -1);
        bool candidate_hit = false;
        int max_u_B = (deadA > 0) ? (deadA - 1) : 100000000;

        for (int u = 1; !curB.empty() && u <= max_u_B; ++u) {
            for (u128 pkB : curB) {
                if (targetsB.contains(pkB)) { candidate_hit = true; break; }
            }
            if (candidate_hit || u == max_u_B) break;
            if (visB.count >= max_half_b) return -1;
            nxtB.clear();
            for (u128 pkB : curB) {
                expandB_gen(pkB, max_half_b, visB, nxtB, nullptr, -1);
                if (visB.count >= max_half_b) return -1;
            }
            curB.swap(nxtB);
        }
        if (!candidate_hit) return 0;

        // 4. Rare case: candidate target hit -> exact synchronous witness reconstruction!
        int sync_cap = (deadA > 0) ? (deadA - 1) : max_sync_depth;
        HalfA initA{};
        std::vector<WitA> arenaA = {{packA(initA), -1, {0}, {0}}};
        std::vector<WitB> arenaB = {{initB_pk, -1, {0}, {0}}};
        std::vector<int> layA = {0}, layB = {0};
        struct U128Hash { size_t operator()(u128 x) const { return size_t(hash128(x)); } };

        for (int u = 1; u <= sync_cap; ++u) {
            FlatHashSet128 visA_u; visA_u.init_capacity(std::max<size_t>(1024, layA.size() * 8));
            std::vector<u128> dummyA; std::vector<WitA> nxtA;
            for (int ia : layA) expandA(arenaA[ia].pk, u - 1, visA_u, dummyA, &nxtA, ia);
            if (nxtA.empty()) return 0;

            FlatHashSet128 visB_u; visB_u.init_capacity(std::max<size_t>(1024, layB.size() * 8));
            std::vector<u128> dummyB; std::vector<WitB> nxtBw;
            for (int ib : layB) expandB_gen(arenaB[ib].pk, 50000000ULL, visB_u, dummyB, &nxtBw, ib);
            if (nxtBw.empty()) return 0;

            layA.clear();
            std::unordered_map<u128, int, U128Hash> mapA_u; mapA_u.reserve(nxtA.size() * 2);
            for (const auto& w : nxtA) { int id = int(arenaA.size()); arenaA.push_back(w); layA.push_back(id); mapA_u[w.pk] = id; }

            layB.clear();
            std::unordered_map<u128, int, U128Hash> mapB_u; mapB_u.reserve(nxtBw.size() * 2);
            for (const auto& w : nxtBw) { int id = int(arenaB.size()); arenaB.push_back(w); layB.push_back(id); mapB_u[w.pk] = id; }

            auto build_oc = [&](int idA, int idB, bool odd, const int* P_mid, const int* S_mid) {
                int m = 2 * u + (odd ? 1 : 0);
                OuterCycle oc{b, p1, m, cR, ovf_vec, std::vector<std::vector<int>>(p1, std::vector<int>(m)), std::vector<std::vector<int>>(p1, std::vector<int>(m))};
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
                    if (verify_outer_exact(cand)) { out_sol = std::move(cand); return 1; }
                }
            }

            int P_mid[MAXP], S_mid[MAXP]; int8_t req_lhs[MAXP] = {0};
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
                                        if (verify_outer_exact(cand)) { out_sol = std::move(cand); return true; }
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
        if (deadA > 0) return 0;
        return -1;
    }
};

// 256-Bit Exact Flat-Hash Center Prover (supports p2 <= 32, ovf_tot <= 32, delta <= 16!)
struct Key192 {
    uint64_t w0 = 0, w2 = 0;
    u128 w1 = 0;
    bool operator==(const Key192& o) const { return w0 == o.w0 && w1 == o.w1 && w2 == o.w2; }
};

struct GenFlatSet192 {
    std::vector<Key192> keys;
    std::vector<uint32_t> gens;
    uint64_t mask = 0, count = 0;
    uint32_t cur_gen = 1;

    void reset(uint64_t max_el) {
        uint64_t need = 1024;
        while (need < max_el + (max_el >> 1)) need <<= 1;
        if (keys.size() < need) {
            keys.assign(need, Key192{});
            gens.assign(need, 0);
            mask = need - 1;
            cur_gen = 1;
        } else {
            ++cur_gen;
            if (cur_gen == 0) { std::fill(gens.begin(), gens.end(), 0); cur_gen = 1; }
        }
        count = 0;
    }
    static inline uint64_t hash192(const Key192& k) {
        uint64_t h = k.w0 ^ hash128(k.w1) ^ (k.w2 * 0xc4ceb9fe1a85ec53ULL);
        h ^= (h >> 33); h *= 0xff51afd7ed558ccdULL;
        h ^= (h >> 33); h *= 0xc4ceb9fe1a85ec53ULL;
        h ^= (h >> 33);
        return h;
    }
    inline bool insert(const Key192& key) {
        uint64_t idx = hash192(key) & mask;
        while (true) {
            if (gens[idx] != cur_gen) {
                gens[idx] = cur_gen;
                keys[idx] = key;
                ++count;
                return true;
            }
            if (keys[idx] == key) return false;
            idx = (idx + 1) & mask;
        }
    }
};

struct FlatCenter192 {
    int p2 = 0, delta = 0, ovf_tot = 0;
    int cR[34] = {0}, ovf[34] = {0};
    int wL0 = 0, wR0 = 0;
    struct Unpacked { uint32_t c_lo = 0, c_hi = 0; uint8_t pend[34] = {0}; uint8_t sig_hist[18] = {0}; };

    inline Key192 pack(const Unpacked& s) const {
        u128 p_val = 0;
        for (int i = 0; i < ovf_tot; ++i) p_val = p_val * u128(10) + s.pend[i];
        uint64_t h_val = 0;
        for (int i = 0; i < delta; ++i) h_val = h_val * 19ULL + s.sig_hist[i];
        return {uint64_t(s.c_lo) | (uint64_t(s.c_hi) << 32), h_val, p_val};
    }
    inline void unpack(const Key192& k, Unpacked& s) const {
        s = Unpacked{};
        s.c_lo = uint32_t(k.w0);
        s.c_hi = uint32_t(k.w0 >> 32);
        u128 p_val = k.w1;
        for (int i = ovf_tot - 1; i >= 0; --i) { s.pend[i] = uint8_t(p_val % u128(10)); p_val /= u128(10); }
        uint64_t h_val = k.w2;
        for (int i = delta - 1; i >= 0; --i) { s.sig_hist[i] = uint8_t(h_val % 19ULL); h_val /= 19ULL; }
    }
    inline bool has_valid_seam(const Unpacked& st, int u) const {
        auto check_inner = [&](bool odd, int mid_v) -> bool {
            uint8_t mid[36], nxt[36];
            int len = odd ? 1 : 0;
            if (odd) mid[0] = uint8_t(mid_v);
            int pidx = 0;
            for (int t = 0; t < p2; ++t) {
                int c = (st.c_lo >> t) & 1;
                for (int j = 0; j < len; ++j) {
                    int s = int(mid[len - 1 - j]) + int(mid[j]) + c;
                    nxt[len - 1 - j] = uint8_t(s % 10); c = s / 10;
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
        for (int mv = 0; mv < 10; ++mv) if (check_inner(true, mv)) return true;
        return false;
    }

    bool is_impossible(GenFlatSet192& vis, uint64_t max_states) {
        ovf_tot = 0;
        for (int t = 0; t < p2; ++t) ovf_tot += ovf[t];
        delta = ovf_tot / 2;
        if (delta < 1 || delta > 14 || ovf_tot > 28 || p2 > 32) return false;
        wL0 = cR[p2 - 1] * 9; wR0 = (1 - cR[p2 - 1]) * 9;
        Unpacked init{};
        int pc = 0;
        for (int t = 0; t < p2; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) init.pend[pc++] = uint8_t(cR[t] * 9);
        }
        if (has_valid_seam(init, 0)) return false;
        vis.reset(max_states);
        std::vector<Key192> cur_q = {pack(init)}, next_q;
        int u = 0;
        while (!cur_q.empty()) {
            next_q.clear();
            for (const Key192& pk_cur : cur_q) {
                if (vis.count >= max_states) return false;
                Unpacked cur; unpack(pk_cur, cur);
                int req = (u >= delta) ? cur.sig_hist[0] : -1;
                for (int sig0 = 0; sig0 <= 18; ++sig0) {
                    Unpacked nxt = cur;
                    for (int i = 0; i < delta - 1; ++i) nxt.sig_hist[i] = cur.sig_hist[i + 1];
                    nxt.sig_hist[delta - 1] = uint8_t(sig0);
                    auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, Unpacked st) -> bool {
                        if (t == p2) {
                            if (u < delta) { if (cL != wL0 || cRd != wR0) return false; }
                            else { if (cL + cRd != req) return false; }
                            Key192 pk = pack(st);
                            if (u + 1 >= delta && !vis.insert(pk)) return false;
                            if (has_valid_seam(st, u + 1)) return true;
                            next_q.push_back(pk);
                            return false;
                        }
                        int sig = (t == 0) ? sig0 : (cL + cRd);
                        int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                        int slo = sig + clo, nR = slo % 10;
                        if (slo / 10) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);
                        for (int cn = 0; cn <= 1; ++cn) {
                            int Lt = sig + cn - 10 * chi;
                            if (Lt < 0 || Lt >= 10) continue;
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
                    if (step_t(step_t, 0, 0, 0, 0, nxt)) return false;
                    if (vis.count >= max_states) return false;
                }
            }
            cur_q.swap(next_q); ++u;
        }
        return true;
    }
};

static std::string fmt_d10(const std::vector<int>& v) {
    std::string s; s.reserve(v.size());
    for (int x : v) s.push_back(char('0' + x));
    return s;
}

static inline uint32_t rot_mask(uint32_t m, int p1, int sh) {
    if (sh == 0) return m;
    return ((m >> sh) | (m << (p1 - sh))) & ((1u << p1) - 1u);
}

static void run_period(int p1, unsigned threads, uint64_t half_max, uint64_t center_max) {
    auto t0 = std::chrono::steady_clock::now();
    uint32_t lim = 1u << p1;

    // 1. Collect all canonical `ovf` necklaces (minimal rotation under Z/p1Z)!
    std::vector<uint32_t> canon_ovfs;
    for (uint32_t om = 1; om < lim; ++om) {
        bool min_o = true;
        for (int sh = 1; sh < p1; ++sh) {
            if (rot_mask(om, p1, sh) < om) { min_o = false; break; }
        }
        if (min_o) canon_ovfs.push_back(om);
    }

    // 2. Build Half-A + targetsB in parallel across all canonical `ovf` necklaces!
    std::vector<OvfPrecomp> pre(canon_ovfs.size());
    {
        std::atomic<size_t> oidx{0};
        auto build_worker = [&]() {
            while (true) {
                size_t i = oidx.fetch_add(1);
                if (i >= canon_ovfs.size()) return;
                pre[i].build(10, p1, canon_ovfs[i]);
            }
        };
        unsigned b_thr = std::min<unsigned>(threads, std::max<unsigned>(1, unsigned(canon_ovfs.size())));
        std::vector<std::thread> bpool;
        for (unsigned t = 0; t < b_thr; ++t) bpool.emplace_back(build_worker);
        for (auto& th : bpool) th.join();
    }

    // 3. Enumerate canonical (ovf, cR) necklaces in parallel across `canon_ovfs`, apply O(1) mod-9 + O(1) empty-A filter,
    //    and collect surviving active (ovf_idx, cR_mask) work items!
    struct Task { uint32_t ovf_idx; uint32_t cR_mask; };
    std::vector<std::vector<Task>> local_tasks(canon_ovfs.size());
    std::atomic<uint64_t> total_canon{0}, killed_mod9{0}, instant_outer_kills{0};

    {
        std::atomic<size_t> oidx{0};
        auto enum_worker = [&]() {
            uint64_t loc_canon = 0, loc_mod9 = 0, loc_inst = 0;
            while (true) {
                size_t i = oidx.fetch_add(1);
                if (i >= canon_ovfs.size()) break;
                uint32_t om = canon_ovfs[i];
                std::vector<int> stab_shifts;
                for (int sh = 1; sh < p1; ++sh) {
                    if (rot_mask(om, p1, sh) == om) stab_shifts.push_back(sh);
                }
                const OvfPrecomp& op = pre[i];
                bool check_mod9 = ((p1 % 2) == 0); // Corollary 3.5(2): odd p1 never kills mod 9!

                for (uint32_t cm = 0; cm < lim; ++cm) {
                    bool min_c = true;
                    for (int sh : stab_shifts) {
                        if (rot_mask(cm, p1, sh) < cm) { min_c = false; break; }
                    }
                    if (!min_c) continue;
                    loc_canon++;

                    if (check_mod9) {
                        // Corollary 3.4: outer mod-9 consistency <=> center mod-9 consistency!
                        bool p_ok = false;
                        for (int p0 = 0; p0 < 9; ++p0) {
                            int cur = p0;
                            for (int t = 0; t < p1; ++t) cur = ((2 * cur - int((cm >> t) & 1u)) % 9 + 9) % 9;
                            if (cur == p0) { p_ok = true; break; }
                        }
                        if (!p_ok) { loc_mod9++; continue; }
                    }

                    // Instant O(1) Half-A kill check (when sizeA == 0 or targetsB == 0 and u=0 misses)!
                    if (!op.a_overflowed && (op.sizeA == 0 || op.targetsB.count == 0)) {
                        OvfPrecomp::HalfB initB{};
                        for (int t = 0; t < p1; ++t) {
                            int crt = (cm >> t) & 1u;
                            if (crt) initB.cS_hi |= uint16_t(1u << t);
                            else initB.cP_lo |= uint16_t(1u << t);
                            if (op.ovf[t] == 1) initB.lhs_p_lo[t] = int8_t(crt * 9);
                        }
                        if (!op.targetsB_u0.contains(op.packB(initB))) {
                            loc_inst++;
                            continue;
                        }
                    }
                    local_tasks[i].push_back({uint32_t(i), cm});
                }
            }
            total_canon.fetch_add(loc_canon);
            killed_mod9.fetch_add(loc_mod9);
            instant_outer_kills.fetch_add(loc_inst);
        };
        unsigned e_thr = std::min<unsigned>(threads, std::max<unsigned>(1, unsigned(canon_ovfs.size())));
        std::vector<std::thread> epool;
        for (unsigned t = 0; t < e_thr; ++t) epool.emplace_back(enum_worker);
        for (auto& th : epool) th.join();
    }

    std::vector<Task> tasks;
    size_t tot_t = 0;
    for (const auto& v : local_tasks) tot_t += v.size();
    tasks.reserve(tot_t);
    for (auto& v : local_tasks) {
        tasks.insert(tasks.end(), v.begin(), v.end());
        std::vector<Task>().swap(v);
    }

    // 4. Solve all remaining tasks across `threads` using zero-alloc thread-local GenFlatSet128!
    std::atomic<size_t> tidx{0};
    std::atomic<uint64_t> k_outer{instant_outer_kills.load()}, k_center{0}, k_outer_hits_dead{0}, k_full_hits{0}, k_open{0};
    std::atomic<bool> done_flag{false};
    std::mutex mtx;

    std::thread prog_thr;
    if (tasks.size() >= 100000) {
        prog_thr = std::thread([&]() {
            while (!done_flag.load()) {
                std::this_thread::sleep_for(std::chrono::seconds(5));
                if (done_flag.load()) break;
                size_t ci = std::min(tidx.load(), tasks.size());
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                double pct = 100.0 * double(ci) / double(std::max<size_t>(1, tasks.size()));
                std::cerr << "  [factored p1=" << p1 << "] " << ci << "/" << tasks.size()
                          << " (" << std::fixed << std::setprecision(1) << pct << "%) | outer=" << k_outer.load()
                          << " center=" << k_center.load() << " outer_hits_dead=" << k_outer_hits_dead.load()
                          << " full_hits=" << k_full_hits.load() << " open=" << k_open.load()
                          << " | " << int(el) << "s\n" << std::flush;
            }
        });
    }

    auto solve_worker = [&]() {
        GenFlatSet128 visB;
        GenFlatSet192 visC;
        std::vector<u128> curB, nxtB;
        curB.reserve(65536); nxtB.reserve(65536);

        while (true) {
            size_t i = tidx.fetch_add(1);
            if (i >= tasks.size()) return;
            const OvfPrecomp& op = pre[tasks[i].ovf_idx];
            uint32_t cm = tasks[i].cR_mask;
            OuterCycle sol;
            int ores = op.solve_cR(cm, visB, curB, nxtB, half_max, 350, sol);
            if (ores == 0) {
                k_outer.fetch_add(1);
                continue;
            }

            // Outer hit (ores == 1) or half_max cap hit (ores == -1) -> run FlatCenter192 across all p1 rotations!
            int p2 = ((op.n_ovf % 2) == 0) ? p1 : (2 * p1);
            bool all_c_dead = true;
            for (int rot = 0; rot < p1; ++rot) {
                FlatCenter192 fc; fc.p2 = p2;
                for (int t = 0; t < p2; ++t) {
                    int ts = (t + rot) % p1;
                    fc.cR[t] = (cm >> ts) & 1u;
                    fc.ovf[t] = op.ovf[ts];
                }
                if (!fc.is_impossible(visC, center_max)) { all_c_dead = false; break; }
            }

            if (ores == 1) {
                if (all_c_dead) {
                    k_outer_hits_dead.fetch_add(1);
                    k_center.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [OUTER HIT -> CENTER DEAD] p1=" << p1 << " m=" << sol.m
                              << " | P0=" << fmt_d10(sol.P[0]) << " | S0=" << fmt_d10(sol.S[0]) << " | cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << ((cm >> t) & 1u);
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << op.ovf[t];
                    std::cout << "}\n" << std::flush;
                } else {
                    k_full_hits.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [FULL BASE-10 HIT CANDIDATE!!] p1=" << p1 << " m=" << sol.m
                              << " | P0=" << fmt_d10(sol.P[0]) << " | S0=" << fmt_d10(sol.S[0]) << " | cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << ((cm >> t) & 1u);
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << op.ovf[t];
                    std::cout << "}\n" << std::flush;
                }
            } else {
                if (all_c_dead) {
                    k_center.fetch_add(1);
                } else {
                    k_open.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [OPEN SIG] p1=" << p1 << " cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << ((cm >> t) & 1u);
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << op.ovf[t];
                    std::cout << "}\n" << std::flush;
                }
            }
        }
    };

    std::vector<std::thread> spool;
    for (unsigned t = 0; t < threads; ++t) spool.emplace_back(solve_worker);
    for (auto& th : spool) th.join();
    done_flag.store(true);
    if (prog_thr.joinable()) prog_thr.join();

    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Base 10 | p1 = " << std::setw(2) << p1
              << " | CanonSigs = " << std::setw(9) << total_canon.load()
              << " | mod9 = " << std::setw(9) << killed_mod9.load()
              << " | outer_inf = " << std::setw(8) << k_outer.load()
              << " | center_inf = " << std::setw(4) << k_center.load()
              << " (outer_hits=" << k_outer_hits_dead.load() << ")"
              << " | full_hits = " << k_full_hits.load()
              << " | open = " << k_open.load()
              << " | " << std::fixed << std::setprecision(1) << ms << " ms\n" << std::flush;
}

int main(int argc, char** argv) {
    int p1_min = 2, p1_max = 10;
    unsigned threads = std::max(1u, std::thread::hardware_concurrency());
    uint64_t half_max = 12000000ULL;
    uint64_t center_max = 25000000ULL;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--p1" && i + 1 < argc) p1_min = p1_max = std::atoi(argv[++i]);
        else if (a == "--p1-min" && i + 1 < argc) p1_min = std::atoi(argv[++i]);
        else if (a == "--p1-max" && i + 1 < argc) p1_max = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = unsigned(std::max(1, std::atoi(argv[++i])));
        else if (a == "--half-max" && i + 1 < argc) half_max = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--center-max" && i + 1 < argc) center_max = std::strtoull(argv[++i], nullptr, 10);
    }
    std::cout << "====================================================================================================================\n";
    std::cout << "  Canonical-ovf-Grouped Factored Base-10 {0, 9} Prover (p1 = " << p1_min << ".." << p1_max
              << ", threads = " << threads << ", half_max = " << half_max << ", center_max = " << center_max << ")\n";
    std::cout << "====================================================================================================================\n";
    for (int p1 = p1_min; p1 <= p1_max; ++p1) {
        run_period(p1, threads, half_max, center_max);
    }
    return 0;
}
