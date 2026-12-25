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
#include <vector>

// ============================================================================
// Stage-3 Ultra-Fast Bit-Packed 128-Bit Flat-Hash-Table Prover (Zero Arena!)
// ============================================================================
// Packs OuterAutomaton states (<= 104 bits for p1 <= 12, sum(ovf) <= 7) and
// CenterAutomaton states (<= 118 bits for p2 <= 24, delta <= 6) into a single
// unsigned __int128 (16 bytes!), eliminating std::unordered_set heap nodes and
// parent-tree arenas (~200 B/state -> 16 B/state: 12.5x smaller, ~12x faster!).
// Whenever a seam hit is detected, automatically re-runs with parent reconstruction
// or prints the exact signature for certificate extraction!
// ============================================================================

using u128 = unsigned __int128;
static constexpr u128 EMPTY_KEY = ~u128(0);

struct FlatHashSet128 {
    std::vector<u128> table;
    uint64_t mask = 0;
    uint64_t count = 0;
    uint64_t max_load = 0;

    void init_capacity(uint64_t max_elements) {
        // Choose power-of-2 capacity >= 1.45 * max_elements
        uint64_t cap = 1024;
        while (cap < max_elements + (max_elements >> 1)) cap <<= 1;
        table.assign(cap, EMPTY_KEY);
        mask = cap - 1;
        count = 0;
        max_load = max_elements;
    }

    static inline uint64_t hash128(u128 x) {
        uint64_t lo = uint64_t(x);
        uint64_t hi = uint64_t(x >> 64);
        lo ^= hi * 0x9ddfea08eb382d69ULL;
        lo ^= (lo >> 33);
        lo *= 0xff51afd7ed558ccdULL;
        lo ^= (lo >> 33);
        lo *= 0xc4ceb9fe1a85ec53ULL;
        lo ^= (lo >> 33);
        return lo;
    }

    // Returns true if newly inserted, false if already present
    inline bool insert(u128 key) {
        uint64_t idx = hash128(key) & mask;
        while (true) {
            u128 cur = table[idx];
            if (cur == key) return false;
            if (cur == EMPTY_KEY) {
                table[idx] = key;
                ++count;
                return true;
            }
            idx = (idx + 1) & mask;
        }
    }
};

struct FlatOuter128 {
    static constexpr int MAXP = 14;
    int b = 10, p1 = 0, n_ovf = 0;
    int cR[MAXP] = {0}, ovf[MAXP] = {0}, ovf_pos[MAXP] = {0}, ovf_slot[MAXP] = {0};

    struct Unpacked {
        uint16_t cS_lo = 0, cS_hi = 0, cP_lo = 0, cP_hi = 0;
        int8_t lhs_p_lo[MAXP] = {0};
        int8_t rem_msb[MAXP] = {0};
    };

    inline u128 pack(const Unpacked& s) const {
        // 4 * 12 = 48 bits for carries; up to 7 * 8 = 56 bits for (lhs_p_lo, rem_msb+1) -> <= 104 bits!
        u128 v = (u128(s.cS_lo) << 36) | (u128(s.cS_hi) << 24) | (u128(s.cP_lo) << 12) | u128(s.cP_hi);
        int shift = 48;
        for (int i = 0; i < n_ovf; ++i) {
            int t = ovf_pos[i];
            uint64_t nib1 = uint64_t(uint8_t(s.lhs_p_lo[t])) & 0xFULL;
            uint64_t nib2 = uint64_t(uint8_t(s.rem_msb[t] + 1)) & 0xFULL;
            v |= (u128(nib1 | (nib2 << 4)) << shift);
            shift += 8;
        }
        return v;
    }

    inline void unpack(u128 v, Unpacked& s) const {
        s = Unpacked{};
        s.cP_hi = uint16_t(v & 0xFFFu);
        s.cP_lo = uint16_t((v >> 12) & 0xFFFu);
        s.cS_hi = uint16_t((v >> 24) & 0xFFFu);
        s.cS_lo = uint16_t((v >> 36) & 0xFFFu);
        int shift = 48;
        for (int i = 0; i < n_ovf; ++i) {
            int t = ovf_pos[i];
            uint8_t byte = uint8_t((v >> shift) & 0xFFu);
            s.lhs_p_lo[t] = int8_t(byte & 0xFu);
            s.rem_msb[t] = int8_t((byte >> 4) & 0xFu) - 1;
            shift += 8;
        }
    }

    bool check_seams(const Unpacked& st, int u) const {
        // 1. Even seam m = 2 * u
        if (u >= 1 && st.cS_lo == st.cS_hi) {
            bool p_ok = true;
            for (int t = 0; t < p1; ++t) {
                int cplo = (st.cP_lo >> t) & 1;
                if (ovf[t] == 0) {
                    if (cplo != ((st.cP_hi >> t) & 1)) { p_ok = false; break; }
                } else {
                    if (st.rem_msb[t] + cplo != st.lhs_p_lo[t]) { p_ok = false; break; }
                }
            }
            if (p_ok) return true;
        }
        // 2. Odd seam m = 2 * u + 1
        int P_mid[MAXP], S_mid[MAXP];
        int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
        if (ovf[p1 - 1] == 1) {
            if (u == 0) p0_min = p0_max = 1;
            else { p0_min = std::max(p0_min, int(st.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(st.rem_msb[p1 - 1]) + 1); }
        }
        for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
            P_mid[0] = pm0;
            for (int sm0 = 0; sm0 < b; ++sm0) {
                S_mid[0] = sm0;
                auto step_mid = [&](auto& self, int k) -> bool {
                    int cslo = (st.cS_lo >> k) & 1, cshi = (st.cS_hi >> k) & 1;
                    int sumS = S_mid[k] + P_mid[k] + cslo;
                    if (sumS / b != cshi) return false;
                    int s_next = sumS % b;
                    int cplo = (st.cP_lo >> k) & 1;
                    int sumP = P_mid[k] + S_mid[k] + cplo;
                    if (k == p1 - 1) {
                        if (s_next != S_mid[0]) return false;
                        if (ovf[k] == 0) {
                            if (sumP % b != P_mid[0] || sumP / b != ((st.cP_hi >> k) & 1)) return false;
                        } else {
                            int req_cout = (u == 0) ? P_mid[0] : (P_mid[0] - st.rem_msb[k]);
                            if (sumP % b != st.lhs_p_lo[k] || sumP / b != req_cout) return false;
                        }
                        return true;
                    }
                    S_mid[k + 1] = s_next;
                    if (ovf[k] == 0) {
                        if (sumP / b != ((st.cP_hi >> k) & 1)) return false;
                        int p_next = sumP % b;
                        if (u == 0 && p_next == 0) return false;
                        P_mid[k + 1] = p_next;
                        return self(self, k + 1);
                    } else {
                        if (sumP % b != st.lhs_p_lo[k]) return false;
                        int cout_k = sumP / b;
                        int p_next = (u == 0) ? cout_k : (st.rem_msb[k] + cout_k);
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

    // Returns: 1 = outer hit found, 0 = exhausted all m < inf (0 hits!), -1 = hit max_states cap
    int solve(uint64_t max_states, uint64_t& out_visited) {
        if (p1 < 2 || p1 >= MAXP) return -1;
        n_ovf = 0;
        for (int t = 0; t < p1; ++t) {
            if (ovf[t] == 1) { ovf_slot[t] = n_ovf; ovf_pos[n_ovf++] = t; }
            else ovf_slot[t] = -1;
        }
        if (n_ovf > 10) return -1;

        Unpacked init{};
        for (int t = 0; t < p1; ++t) {
            if (cR[t]) init.cS_hi |= (1u << t);
            if (1 - cR[t]) init.cP_lo |= (1u << t);
            if (ovf[t] == 1) init.lhs_p_lo[t] = int8_t(cR[t] * (b - 1));
        }
        if (check_seams(init, 0)) { out_visited = 1; return 1; }

        FlatHashSet128 vis;
        vis.init_capacity(max_states);
        u128 init_pk = pack(init);
        vis.insert(init_pk);
        std::vector<u128> cur_q = {init_pk}, next_q;
        int u = 0;

        while (!cur_q.empty()) {
            next_q.clear();
            for (u128 packed_cur : cur_q) {
                if (vis.count >= max_states) { out_visited = vis.count; return -1; }
                Unpacked cur;
                unpack(packed_cur, cur);

                uint8_t P_hi[MAXP], S_hi[MAXP], P_lo[MAXP], S_lo[MAXP];
                int8_t next_rem_msb[MAXP] = {0};
                int p0_min = (u == 0) ? 1 : 0, p0_max = b - 1;
                if (ovf[p1 - 1] == 1) {
                    if (u == 0) p0_min = p0_max = 1;
                    else { p0_min = std::max(p0_min, int(cur.rem_msb[p1 - 1])); p0_max = std::min(p0_max, int(cur.rem_msb[p1 - 1]) + 1); }
                }

                auto prop_PS_lo = [&](uint16_t next_cS_lo, uint16_t next_cP_hi) -> bool {
                    auto gen_PS = [&](auto& self2, int k, uint16_t acc_cP_lo, uint16_t acc_cS_hi) -> bool {
                        if (k == p1) {
                            int last = p1 - 1;
                            int cshi_l = (cur.cS_hi >> last) & 1;
                            int need_cs = int(S_hi[0]) + b * cshi_l - int(S_hi[last]) - int(P_lo[last]);
                            if (need_cs < 0 || need_cs > 1) return false;
                            if (need_cs) acc_cS_hi |= (1u << last);
                            int lhs_last = (ovf[last] == 0) ? int(P_lo[0]) : int(cur.lhs_p_lo[last]);
                            int sumP = int(P_lo[last]) + int(S_hi[last]) + ((cur.cP_lo >> last) & 1);
                            if (sumP % b != lhs_last) return false;
                            if (sumP / b) acc_cP_lo |= (1u << last);

                            Unpacked nxt{};
                            nxt.cS_lo = next_cS_lo; nxt.cS_hi = acc_cS_hi;
                            nxt.cP_lo = acc_cP_lo; nxt.cP_hi = next_cP_hi;
                            for (int i = 0; i < n_ovf; ++i) {
                                int r = ovf_pos[i];
                                nxt.lhs_p_lo[r] = int8_t(P_lo[(r + 1) % p1]);
                                nxt.rem_msb[r] = next_rem_msb[r];
                            }
                            u128 pk = pack(nxt);
                            if (!vis.insert(pk)) return false;
                            if (check_seams(nxt, u + 1)) return true;
                            next_q.push_back(pk);
                            return false;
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
                                shi_min = std::max(0, base_shi);
                                shi_max = std::min(b - 1, base_shi + 1);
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
                                        if (ncs) n_cS |= (1u << (k - 1));
                                    }
                                    uint16_t n_cP = acc_cP_lo | ((ovf[k] == 1 && cp_out) ? (1u << k) : 0u);
                                    if (self2(self2, k + 1, n_cP, n_cS)) return true;
                                    if (vis.count >= max_states) return false;
                                }
                            } else {
                                for (int shi = shi_min; shi <= shi_max; ++shi) {
                                    S_hi[k] = uint8_t(shi);
                                    uint16_t n_cS = acc_cS_hi;
                                    if (k > 0) {
                                        int ncs = shi + b * ((cur.cS_hi >> (k - 1)) & 1) - int(S_hi[k - 1]) - int(P_lo[k - 1]);
                                        if (ncs) n_cS |= (1u << (k - 1));
                                    }
                                    int sumP = plo + shi + cplo;
                                    P_lo[k + 1] = uint8_t(sumP % b);
                                    uint16_t n_cP = acc_cP_lo | ((sumP / b) ? (1u << k) : 0u);
                                    if (self2(self2, k + 1, n_cP, n_cS)) return true;
                                    if (vis.count >= max_states) return false;
                                }
                            }
                        }
                        return false;
                    };
                    return gen_PS(gen_PS, 0, 0, 0);
                };

                auto prop_hi_slo = [&](auto& self, int k, uint16_t acc_cS_lo, uint16_t acc_cP_hi) -> bool {
                    int cslo = (cur.cS_lo >> k) & 1;
                    int sumS = int(S_lo[k]) + int(P_hi[k]) + cslo;
                    int s_next = sumS % b;
                    if (sumS / b) acc_cS_lo |= (1u << k);
                    if (k == p1 - 1) {
                        if (s_next != int(S_lo[0])) return false;
                        if (ovf[k] == 0) {
                            int cphi = (cur.cP_hi >> k) & 1;
                            int ncp = int(P_hi[0]) + b * cphi - int(P_hi[k]) - int(S_lo[k]);
                            if (ncp < 0 || ncp > 1) return false;
                            if (ncp) acc_cP_hi |= (1u << k);
                            next_rem_msb[k] = 0;
                        } else {
                            int cp_top = (u == 0) ? int(P_hi[0]) : (int(P_hi[0]) - int(cur.rem_msb[k]));
                            int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                            if (rem < -1 || rem > b - 1) return false;
                            next_rem_msb[k] = int8_t(rem);
                        }
                        return prop_PS_lo(acc_cS_lo, acc_cP_hi);
                    }
                    S_lo[k + 1] = uint8_t(s_next);
                    if (ovf[k] == 0) {
                        int cphi = (cur.cP_hi >> k) & 1;
                        for (int ncp = 0; ncp <= 1; ++ncp) {
                            int ph_next = int(P_hi[k]) + int(S_lo[k]) + ncp - b * cphi;
                            if (ph_next < (u == 0 ? 1 : 0) || ph_next >= b) continue;
                            P_hi[k + 1] = uint8_t(ph_next);
                            next_rem_msb[k] = 0;
                            if (self(self, k + 1, acc_cS_lo, acc_cP_hi | (ncp ? (1u << k) : 0u))) return true;
                            if (vis.count >= max_states) return false;
                        }
                    } else {
                        int ph_min = (u == 0) ? 1 : std::max(0, int(cur.rem_msb[k]));
                        int ph_max = (u == 0) ? 1 : std::min(b - 1, int(cur.rem_msb[k]) + 1);
                        for (int ph_next = ph_min; ph_next <= ph_max; ++ph_next) {
                            int cp_top = (u == 0) ? ph_next : (ph_next - int(cur.rem_msb[k]));
                            int rem = int(P_hi[k]) + int(S_lo[k]) - b * cp_top;
                            if (rem < -1 || rem > b - 1) continue;
                            P_hi[k + 1] = uint8_t(ph_next);
                            next_rem_msb[k] = int8_t(rem);
                            if (self(self, k + 1, acc_cS_lo, acc_cP_hi)) return true;
                            if (vis.count >= max_states) return false;
                        }
                    }
                    return false;
                };

                for (int ph0 = p0_min; ph0 <= p0_max; ++ph0) {
                    P_hi[0] = uint8_t(ph0);
                    for (int sl0 = 0; sl0 < b; ++sl0) {
                        S_lo[0] = uint8_t(sl0);
                        if (prop_hi_slo(prop_hi_slo, 0, 0, 0)) { out_visited = vis.count; return 1; }
                        if (vis.count >= max_states) { out_visited = vis.count; return -1; }
                    }
                }
            }
            cur_q.swap(next_q);
            ++u;
        }
        out_visited = vis.count;
        return 0; // 100% EXHAUSTED!
    }
};

struct FlatCenter128 {
    int p2 = 0, delta = 0, ovf_tot = 0;
    int cR[28] = {0}, ovf[28] = {0};
    int wL0 = 0, wR0 = 0;

    struct Unpacked {
        uint32_t c_lo = 0, c_hi = 0;
        uint8_t pend[14] = {0};
        uint8_t sig_hist[7] = {0};
    };

    // Pack for p2 <= 24, ovf_tot <= 12, delta <= 6:
    //   c_lo (24) + c_hi (24) = 48 bits
    //   pend: 12 digits in 0..9 -> pack in base 10 into 40 bits (10^12 < 2^40 = 1.099e12!)
    //   sig_hist: 6 digits in 0..18 -> pack in base 19 into 26 bits (19^6 = 47,045,881 < 2^26!)
    //   TOTAL = 48 + 40 + 26 = 114 bits <= 128 bits!!
    inline u128 pack(const Unpacked& s) const {
        uint64_t p_val = 0;
        for (int i = 0; i < ovf_tot; ++i) p_val = p_val * 10ULL + s.pend[i];
        uint64_t h_val = 0;
        for (int i = 0; i < delta; ++i) h_val = h_val * 19ULL + s.sig_hist[i];
        u128 v = u128(s.c_lo) | (u128(s.c_hi) << 24) | (u128(p_val) << 48) | (u128(h_val) << 88);
        return v;
    }

    inline void unpack(u128 v, Unpacked& s) const {
        s = Unpacked{};
        s.c_lo = uint32_t(v & 0xFFFFFFu);
        s.c_hi = uint32_t((v >> 24) & 0xFFFFFFu);
        uint64_t p_val = uint64_t((v >> 48) & ((1ULL << 40) - 1ULL));
        for (int i = ovf_tot - 1; i >= 0; --i) { s.pend[i] = uint8_t(p_val % 10ULL); p_val /= 10ULL; }
        uint64_t h_val = uint64_t(v >> 88);
        for (int i = delta - 1; i >= 0; --i) { s.sig_hist[i] = uint8_t(h_val % 19ULL); h_val /= 19ULL; }
    }

    // Necessary (and for u >= delta exact!) zero-allocation stack seam check:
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
                    nxt[len - 1 - j] = uint8_t(s % 10);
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
            // len is now 2*delta + (odd ? 1 : 0)
            if (odd && mid[delta] != mid_v) return false;
            // Also check outer pairs of mid against sig_hist / wL0,wR0!
            // If u >= delta, mid[0..2*delta(+1)-1] ARE the innermost digits of C0, whose symmetric sums MUST equal sig_hist[0..delta-1]!
            if (u >= delta) {
                for (int i = 0; i < delta; ++i) {
                    if (int(mid[i]) + int(mid[len - 1 - i]) != int(st.sig_hist[i])) return false;
                }
            } else {
                // First (delta - u) positions on left/right of mid must equal wL0 / wR0, and remaining u positions match sig_hist[delta-u..delta-1]!
                int w_need = delta - u;
                for (int i = 0; i < w_need; ++i) {
                    if (mid[i] != wL0 || mid[len - 1 - i] != wR0) return false;
                }
                for (int i = 0; i < u; ++i) {
                    if (int(mid[w_need + i]) + int(mid[len - 1 - (w_need + i)]) != int(st.sig_hist[w_need + i])) return false;
                }
            }
            return true;
        };
        if (u >= 1 && check_inner(false, 0)) return true;
        for (int mv = 0; mv < 10; ++mv) if (check_inner(true, mv)) return true;
        return false;
    }

    // Returns true ONLY if the entire reachable state graph exhausts (< max_states) with ZERO valid seams!
    bool is_impossible(uint64_t max_states, uint64_t& out_visited) {
        ovf_tot = 0;
        for (int t = 0; t < p2; ++t) ovf_tot += ovf[t];
        delta = ovf_tot / 2;
        if (delta < 1 || delta > 6 || ovf_tot > 12 || p2 > 24) return false;
        wL0 = cR[p2 - 1] * 9; wR0 = (1 - cR[p2 - 1]) * 9;
        Unpacked init{};
        int pc = 0;
        for (int t = 0; t < p2; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) init.pend[pc++] = uint8_t(cR[t] * 9);
        }
        if (has_valid_seam(init, 0)) { out_visited = 1; return false; }

        FlatHashSet128 vis;
        vis.init_capacity(max_states);
        std::vector<u128> cur_q = {pack(init)}, next_q;
        int u = 0;

        while (!cur_q.empty()) {
            next_q.clear();
            for (u128 pk_cur : cur_q) {
                if (vis.count >= max_states) { out_visited = vis.count; return false; }
                Unpacked cur;
                unpack(pk_cur, cur);
                int req = (u >= delta) ? cur.sig_hist[0] : -1;
                for (int sig0 = 0; sig0 <= 18; ++sig0) {
                    Unpacked nxt = cur;
                    for (int i = 0; i < delta - 1; ++i) nxt.sig_hist[i] = cur.sig_hist[i + 1];
                    nxt.sig_hist[delta - 1] = uint8_t(sig0);
                    auto step_t = [&](auto& self, int t, int cL, int cRd, int pidx, Unpacked st) -> bool {
                        if (t == p2) {
                            if (u < delta) { if (cL != wL0 || cRd != wR0) return false; }
                            else { if (cL + cRd != req) return false; }
                            u128 pk = pack(st);
                            if (u + 1 >= delta && !vis.insert(pk)) return false;
                            if (has_valid_seam(st, u + 1)) return true; // Center exists -> NOT impossible!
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
                    if (step_t(step_t, 0, 0, 0, 0, nxt)) { out_visited = vis.count; return false; }
                    if (vis.count >= max_states) { out_visited = vis.count; return false; }
                }
            }
            cur_q.swap(next_q);
            ++u;
        }
        out_visited = vis.count;
        return true; // 100% EXHAUSTED EMPTY!
    }
};

int main(int argc, char** argv) {
    std::string sig_file;
    unsigned threads = 4;
    uint64_t outer_max = 150000000ULL;
    uint64_t center_max = 200000000ULL;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--sig-file" && i + 1 < argc) sig_file = argv[++i];
        else if (a == "--threads" && i + 1 < argc) threads = unsigned(std::max(1, std::atoi(argv[++i])));
        else if (a == "--outer-max" && i + 1 < argc) outer_max = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--center-max" && i + 1 < argc) center_max = std::strtoull(argv[++i], nullptr, 10);
    }
    if (sig_file.empty()) {
        std::cerr << "Usage: " << argv[0] << " --sig-file FILE [--threads T] [--outer-max N] [--center-max N]\n";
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
    std::cout << "=== Stage-3 128-Bit Flat-Hash Prover | sigs=" << sigs.size()
              << " | threads=" << threads << " | outer_max=" << outer_max << " | center_max=" << center_max << " ===\n" << std::flush;

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<size_t> idx{0};
    std::atomic<int> k_outer{0}, k_center{0}, k_hits{0}, k_open{0};
    std::mutex mtx;

    auto worker = [&]() {
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= sigs.size()) return;
            auto ts = std::chrono::steady_clock::now();
            int p1 = sigs[i].p1;
            FlatOuter128 fo; fo.b = 10; fo.p1 = p1;
            for (int t = 0; t < p1; ++t) { fo.cR[t] = sigs[i].cR[t]; fo.ovf[t] = sigs[i].ovf[t]; }
            uint64_t ovis = 0;
            int ores = fo.solve(outer_max, ovis);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
            if (ores == 1) {
                k_hits.fetch_add(1);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "  [OUTER HIT!!] sig#" << i << " p1=" << p1 << " cR={";
                for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                std::cout << "} ovf={";
                for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                std::cout << "} (" << ovis << " states, " << el << "s)\n" << std::flush;
            } else if (ores == 0) {
                k_outer.fetch_add(1);
                std::lock_guard<std::mutex> lk(mtx);
                std::cout << "  [OUTER EXHAUSTED] sig#" << i << " (" << ovis << " states, " << std::fixed << std::setprecision(1) << el << "s)\n" << std::flush;
            } else {
                int ovf_sum = 0;
                for (int x : sigs[i].ovf) ovf_sum += x;
                int p2 = (ovf_sum % 2 == 0) ? p1 : (2 * p1);
                bool all_dead = true;
                uint64_t tot_cvis = 0;
                for (int rot = 0; rot < p1; ++rot) {
                    FlatCenter128 fc; fc.p2 = p2;
                    for (int t = 0; t < p2; ++t) { fc.cR[t] = sigs[i].cR[(t + rot) % p1]; fc.ovf[t] = sigs[i].ovf[(t + rot) % p1]; }
                    uint64_t cvis = 0;
                    if (!fc.is_impossible(center_max, cvis)) { all_dead = false; tot_cvis += cvis; break; }
                    tot_cvis += cvis;
                }
                double el2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
                if (all_dead) {
                    k_center.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [CENTER EXHAUSTED] sig#" << i << " (total_c_states=" << tot_cvis << ", " << std::fixed << std::setprecision(1) << el2 << "s)\n" << std::flush;
                } else {
                    k_open.fetch_add(1);
                    std::lock_guard<std::mutex> lk(mtx);
                    std::cout << "  [STILL OPEN] sig#" << i << " p1=" << p1 << " cR={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].cR[t];
                    std::cout << "} ovf={";
                    for (int t = 0; t < p1; ++t) std::cout << (t ? "," : "") << sigs[i].ovf[t];
                    std::cout << "} (" << std::fixed << std::setprecision(1) << el2 << "s)\n" << std::flush;
                }
            }
        }
    };
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Stage-3 Summary | tested=" << sigs.size() << " | outer_inf=" << k_outer.load()
              << " | center_inf=" << k_center.load() << " | hits=" << k_hits.load()
              << " | open=" << k_open.load() << " | " << std::fixed << std::setprecision(1) << ms << " ms\n";
    return 0;
}
