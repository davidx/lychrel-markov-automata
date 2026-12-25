#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

// Ultra-fast solver specifically for the p1=2, p2=4 Seal family across b = 2..500!
// Uses the exact reduced Period-2 Outer Equations:
//   P0[0] = 1, P1[0] = b - 1, P0[i] + P1[i] = b - 1 (for i = 1..m-1).
//   In the rotated frame (starting at P1, so wL0 = 0, wR0 = b-1, matching Base 26/50/98!):
//     cR = {1, 0}, ovf = {1, 0}.
// Let's use CenterAutomaton (O(b), p2 = 4 -> 16 carry states!) + reduced Period-2 Outer DFS!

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

// Solve reduced Period-2 Outer Shell of width m (in unrotated frame: cR={0,1}, ovf={0,1}, P0[0]=1):
// Equations:
//   (A) rev(S0) + 2 * P0 == b^m + b^{m-1} - 2
//   (B) rev(S0 + rev(P0)) == (b + 1) * P0 + b - b^m - b^{m-1}   (with S0 + rev(P0) < b^m!)
// Look at outside-in on P0 alone!
// Let p[0 .. m-1] be digits of P0 (MSB first, p[0] = 1!).
// From (A), at column j from RIGHT (LSB j = 0 .. m-1, corresponding to MSB index i = m - 1 - j):
//   S0[j] + 2 * p[m - 1 - j] + cA[j] == rhsA(j) + b * cA[j+1]
//   Notice at j = 0: S0[0] + 2*p[m-1] == (b - 2) + b * cA[1]!
//   For 0 < j < m - 1: S0[j] + 2*p[m - 1 - j] + cA[j] == (b - 1) + b * cA[j+1]!
//   For j == m - 1: S0[m-1] + 2*p[0] + cA[m-1] == b! (Since p[0] = 1, S0[m-1] + cA[m-1] == b - 2!)
//
//WAIT A SECOND!! Look how deterministic outside-in on (p[u], p[m-1-u]) is:
// At layer u = 0 .. (m-1)/2, there are ONLY TWO digits of P0: `p_hi = p[u]` and `p_lo = p[m - 1 - u]`!
// Even simpler: write a clean outside-in Markov BFS specifically for p1 = 2 where P1[u] = (u==0 ? b-1 : b-1-p_hi)
// and P1[lo] = (b - 1 - p_lo) ARE FIXED IN O(1) — ZERO BRANCHING ON P1, S0, OR S1!!

struct GenFlatSet64 {
    std::vector<uint64_t> keys;
    std::vector<uint32_t> gens;
    uint64_t mask = 0;
    uint32_t cur_gen = 1;

    void ensure_capacity(uint64_t max_el) {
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
    }
    static inline uint64_t hash64(uint64_t x) {
        x ^= (x >> 33);
        x *= 0xff51afd7ed558ccdULL;
        x ^= (x >> 33);
        x *= 0xc4ceb9fe1a85ec53ULL;
        x ^= (x >> 33);
        return x;
    }
    // Returns true if newly inserted, false if already present
    inline bool insert(uint64_t key) {
        uint64_t idx = hash64(key) & mask;
        while (true) {
            if (gens[idx] != cur_gen) {
                gens[idx] = cur_gen;
                keys[idx] = key;
                return true;
            }
            if (keys[idx] == key) return false;
            idx = (idx + 1) & mask;
        }
    }
};

struct FastP2Outer {
    int b;
    // Work in frame cR = {0, 1}, ovf = {0, 1}:
    //   P0[0] = 1, P1[0] = b - 1; for k >= 1, P0[k] + P1[k] = b - 1!
    //   1) S1 = S0 + rev(P0) < b^m          (cS0_hi = 0)
    //   2) P1 = P0 + rev(S0) + 1 < b^m      (cP0_hi = 0, cP0_lo_init = 1)
    //   3) S0 + b^m = S1 + rev(P1)          (automatic once P0+P1 = b^m+b^{m-1}-1 and S1=S0+rev(P0)!)
    //   4) b * P0 + (b - 1) = P1 + rev(S1)  (cP1_lo_init = 0, emits b-1 at LSB 0!)

    struct State {
        uint8_t cS0_lo, cS0_hi; // carries for S1 = S0 + rev(P0)
        uint8_t cP0_lo, cP0_hi; // carries for P1 = P0 + rev(S0) + 1
        uint8_t cP1_lo;         // carry into LSB u of P1 + rev(S1) == b*P0 + (b-1)
        int32_t lhs_p1_lo;      // required (P1_lo + S1_hi + cP1_lo) % b (= b-1 at u=0, else prev P0_lo!)
        int32_t rem_p1_msb;     // from prev MSB of eq 4: P1_hi + S1_lo - b * cp_top in [-1, b-1]
        bool operator==(const State& o) const {
            return cS0_lo == o.cS0_lo && cS0_hi == o.cS0_hi && cP0_lo == o.cP0_lo &&
                   cP0_hi == o.cP0_hi && cP1_lo == o.cP1_lo && lhs_p1_lo == o.lhs_p1_lo && rem_p1_msb == o.rem_p1_msb;
        }
    };
    struct Hash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.cS0_lo) << 40) | (uint64_t(s.cS0_hi) << 32) |
                         (uint64_t(s.cP0_lo) << 24) | (uint64_t(s.cP0_hi) << 16) |
                         (uint64_t(s.cP1_lo) << 8);
            h ^= uint64_t(uint32_t(s.lhs_p1_lo + 4)) * 1315423911ULL;
            h ^= uint64_t(uint32_t(s.rem_p1_msb + 4)) * 2654435761ULL;
            return size_t(h);
        }
    };
    struct Node {
        State st;
        int parent, depth;
        int p0_hi, p0_lo, s0_hi, s0_lo;
    };

    std::vector<Node> arena;
    std::vector<int> sol_P0, sol_S0, sol_P1, sol_S1;

    bool verify_full(const std::vector<int>& P0, const std::vector<int>& S0, std::vector<int>& P1, std::vector<int>& S1) const {
        int m = static_cast<int>(P0.size());
        if (m < 1 || P0[0] == 0) return false;
        S1.resize(m); P1.resize(m);
        int c = 0;
        for (int j = 0; j < m; ++j) {
            int s = S0[m - 1 - j] + P0[j] + c;
            S1[m - 1 - j] = s % b; c = s / b;
        }
        if (c != 0) return false;
        c = 1;
        for (int j = 0; j < m; ++j) {
            int s = P0[m - 1 - j] + S0[j] + c;
            P1[m - 1 - j] = s % b; c = s / b;
        }
        if (c != 0 || P1[0] == 0) return false;
        c = 0;
        for (int j = 0; j < m; ++j) {
            int s = S1[m - 1 - j] + P1[j] + c;
            if (s % b != S0[m - 1 - j]) return false;
            c = s / b;
        }
        if (c != 1) return false;
        c = 0;
        for (int j = 0; j < m; ++j) {
            int s = P1[m - 1 - j] + S1[j] + c;
            int exp = (j == 0) ? (b - 1) : P0[m - j];
            if (s % b != exp) return false;
            c = s / b;
        }
        if (c != P0[0]) return false;
        // Non-palindromic
        bool pal0 = true, pal1 = true;
        for (int i = 0; i < m; ++i) {
            if (P0[i] != S0[m - 1 - i]) pal0 = false;
            if (P1[i] != S1[m - 1 - i]) pal1 = false;
        }
        return !pal0 && !pal1;
    }

    bool check_seams(int idx) {
        const Node& nd = arena[idx];
        int u = nd.depth;
        // 1. Even m = 2 * u
        if (u >= 1 && nd.st.cS0_lo == nd.st.cS0_hi && nd.st.cP0_lo == nd.st.cP0_hi &&
            nd.st.rem_p1_msb + nd.st.cP1_lo == nd.st.lhs_p1_lo) {
            int m = 2 * u;
            std::vector<int> P0(m), S0(m), P1, S1;
            int cur = idx;
            for (int r = u - 1; r >= 0; --r) {
                P0[r] = arena[cur].p0_hi; P0[m - 1 - r] = arena[cur].p0_lo;
                S0[r] = arena[cur].s0_hi; S0[m - 1 - r] = arena[cur].s0_lo;
                cur = arena[cur].parent;
            }
            if (verify_full(P0, S0, P1, S1)) {
                sol_P0 = P0; sol_S0 = S0; sol_P1 = P1; sol_S1 = S1;
                return true;
            }
        }
        // 2. Odd m = 2 * u + 1: middle digit p_mid!
        // Notice P0_mid is RESTRICTED TO AT MOST 2 VALUES by rem_p1_msb (when u > 0) or 1 (when u == 0)!!
        int p_min = (u == 0) ? 1 : std::max(0, int(nd.st.rem_p1_msb));
        int p_max = (u == 0) ? 1 : std::min(b - 1, int(nd.st.rem_p1_msb) + 1);
        for (int pm = p_min; pm <= p_max; ++pm) {
            int p1m = (u == 0) ? (b - 1) : (b - 1 - pm);
            // From P0_mid + S0_mid + cP0_lo == P1_mid + b * cP0_hi -> S0_mid IS UNIQUELY FORCED!!
            int sm = p1m + b * nd.st.cP0_hi - pm - nd.st.cP0_lo;
            if (sm < 0 || sm >= b) continue;
            int m = 2 * u + 1;
            std::vector<int> P0(m), S0(m), P1, S1;
            P0[u] = pm; S0[u] = sm;
            int cur = idx;
            for (int r = u - 1; r >= 0; --r) {
                P0[r] = arena[cur].p0_hi; P0[m - 1 - r] = arena[cur].p0_lo;
                S0[r] = arena[cur].s0_hi; S0[m - 1 - r] = arena[cur].s0_lo;
                cur = arena[cur].parent;
            }
            if (verify_full(P0, S0, P1, S1)) {
                sol_P0 = P0; sol_S0 = S0; sol_P1 = P1; sol_S1 = S1;
                return true;
            }
        }
        return false;
    }

    // O(1) branching per state — COMPLETELY INDEPENDENT OF BASE b!!
    // Look why:
    //   1) `p0_hi` is restricted to `1` (at u=0) or `{rem_p1_msb, rem_p1_msb + 1}` (2 choices at u > 0)!!
    //   2) `p1_hi` = (u==0 ? b-1 : b-1 - p0_hi) (1 choice)!
    //   3) From MSB of eq 2 (`p0_hi + s0_lo + cP0_hi_new == p1_hi + b * cP0_hi`):
    //      Guessing `cP0_hi_new in {0, 1}` UNIQUELY FIXES `s0_lo` (<= 2 choices)!!
    //   4) From LSB of eq 1 (`s0_lo + p0_hi + cS0_lo == s1_lo + b * cS0_lo_new`):
    //      UNIQUELY FIXES `s1_lo` AND `cS0_lo_new` (1 choice)!!
    //   5) Now we also need `(p0_lo, s0_hi, s1_hi)`:
    //      Look at the THREE equations coupling `p0_lo`, `s0_hi`, `s1_hi` (with `p1_lo = b - 1 - p0_lo`!):
    //        (i)   LSB of eq 2: `p0_lo + s0_hi + cP0_lo == (b - 1 - p0_lo) + b * cP0_lo_new`
    //              => `2 * p0_lo + s0_hi == (b - 1 - cP0_lo) + b * cP0_lo_new`
    //        (ii)  MSB of eq 1: `s0_hi + p0_lo + cS0_hi_new == s1_hi + b * cS0_hi`
    //              => `s1_hi == p0_lo + s0_hi + cS0_hi_new - b * cS0_hi`
    //        (iii) LSB of eq 4: `(b - 1 - p0_lo) + s1_hi + cP1_lo == lhs_p1_lo + b * cP1_lo_new`!
    //      SUBSTITUTE (ii) INTO (iii)!! `p0_lo` CANCELS:
    //        `(b - 1) + s0_hi + cS0_hi_new - b * cS0_hi + cP1_lo == lhs_p1_lo + b * cP1_lo_new`!!
    //      SO GUESSING `(cS0_hi_new, cP1_lo_new) in {0,1}^2` **UNIQUELY FIXES `s0_hi` IN O(1)**,
    //      AND THEN EQUATION (i) (`2 * p0_lo == ... - s0_hi`) **UNIQUELY FIXES `p0_lo` IN O(1)**!!
    //
    // ZERO LOOPS OF SIZE `b`!! PURE O(1) ARITHMETIC EVEN FOR BASE b = 1,000,000,000!!
    static inline uint64_t pack_state(const State& s) {
        uint64_t flags = uint64_t(s.cS0_lo) | (uint64_t(s.cS0_hi) << 1) |
                         (uint64_t(s.cP0_lo) << 2) | (uint64_t(s.cP0_hi) << 3) |
                         (uint64_t(s.cP1_lo) << 4);
        return flags | (uint64_t(uint32_t(s.lhs_p1_lo + 2)) << 5) | (uint64_t(uint32_t(s.rem_p1_msb + 2)) << 34);
    }

    bool solve(GenFlatSet64& visited, int max_depth = 200, uint64_t max_arena = 2000000ULL) {
        State init{0, 0, 1, 0, 0, static_cast<int32_t>(b - 1), 0};
        arena.clear();
        arena.push_back({init, -1, 0, 0, 0, 0, 0});
        if (check_seams(0)) return true;

        visited.ensure_capacity(max_arena);
        visited.insert(pack_state(init));
        size_t q_head = 0;
        while (q_head < arena.size()) {
            if (arena.size() >= max_arena) return false;
            int cur_idx = static_cast<int>(q_head++);
            Node cur = arena[cur_idx];
            int u = cur.depth;
            if (u >= max_depth) continue;

            int p_min = (u == 0) ? 1 : std::max(0, int(cur.st.rem_p1_msb));
            int p_max = (u == 0) ? 1 : std::min(b - 1, int(cur.st.rem_p1_msb) + 1);

            for (int p0_hi = p_min; p0_hi <= p_max; ++p0_hi) {
                int p1_hi = (u == 0) ? (b - 1) : (b - 1 - p0_hi);
                int cp1_top = (u == 0) ? 1 : (p0_hi - cur.st.rem_p1_msb);

                for (int cP0_hi_new = 0; cP0_hi_new <= 1; ++cP0_hi_new) {
                    int s0_lo = p1_hi + b * cur.st.cP0_hi - p0_hi - cP0_hi_new;
                    if (s0_lo < 0 || s0_lo >= b) continue;

                    int sum_s0_lo = s0_lo + p0_hi + cur.st.cS0_lo;
                    int s1_lo = sum_s0_lo % b;
                    int cS0_lo_new = sum_s0_lo / b;

                    int rem_p1_new = p1_hi + s1_lo - b * cp1_top;
                    if (rem_p1_new < -1 || rem_p1_new > b - 1) continue;

                    for (int cS0_hi_new = 0; cS0_hi_new <= 1; ++cS0_hi_new) {
                        for (int cP1_lo_new = 0; cP1_lo_new <= 1; ++cP1_lo_new) {
                            int s0_hi = cur.st.lhs_p1_lo + b * cP1_lo_new - (b - 1) - cS0_hi_new + b * cur.st.cS0_hi - cur.st.cP1_lo;
                            if (s0_hi < 0 || s0_hi >= b) continue;

                            for (int cP0_lo_new = 0; cP0_lo_new <= 1; ++cP0_lo_new) {
                                int two_p0_lo = (b - 1 - cur.st.cP0_lo) + b * cP0_lo_new - s0_hi;
                                if (two_p0_lo < 0 || two_p0_lo % 2 != 0) continue;
                                int p0_lo = two_p0_lo / 2;
                                if (p0_lo >= b) continue;

                                int s1_hi = p0_lo + s0_hi + cS0_hi_new - b * cur.st.cS0_hi;
                                if (s1_hi < 0 || s1_hi >= b) continue;

                                State nxt{
                                    static_cast<uint8_t>(cS0_lo_new),
                                    static_cast<uint8_t>(cS0_hi_new),
                                    static_cast<uint8_t>(cP0_lo_new),
                                    static_cast<uint8_t>(cP0_hi_new),
                                    static_cast<uint8_t>(cP1_lo_new),
                                    static_cast<int32_t>(p0_lo),
                                    static_cast<int32_t>(rem_p1_new)
                                };
                                if (!visited.insert(pack_state(nxt))) continue;

                                int new_idx = static_cast<int>(arena.size());
                                arena.push_back({nxt, cur_idx, u + 1, p0_hi, p0_lo, s0_hi, s0_lo});
                                if (check_seams(new_idx)) return true;
                            }
                        }
                    }
                }
            }
        }
        return false;
    }
};

// Also include CenterAutomaton for p2 = 4, cR = {0, 1, 0, 1}, ovf = {0, 1, 0, 1} (and rotation {1, 0, 1, 0})!
struct FastP4Center {
    int b;
    std::vector<int> cR, ovf;
    int wL0, wR0;

    struct State {
        uint8_t c_lo, c_hi;
        uint32_t pend0, pend1, sig_last;
        bool operator==(const State& o) const {
            return c_lo == o.c_lo && c_hi == o.c_hi && pend0 == o.pend0 && pend1 == o.pend1 && sig_last == o.sig_last;
        }
    };
    struct Hash {
        size_t operator()(const State& s) const {
            return (uint64_t(s.c_lo) << 40) ^ (uint64_t(s.c_hi) << 32) ^
                   (uint64_t(s.pend0) * 1315423911ULL) ^ (uint64_t(s.pend1) * 2654435761ULL) ^ s.sig_last;
        }
    };
    struct Node { State st; int parent, depth; };
    std::vector<Node> arena;
    std::vector<int> sol_C0;

    bool verify_exact(const std::vector<int>& cand) const {
        BigBase cur{cand};
        for (int t = 0; t < 4; ++t) {
            int n = static_cast<int>(cur.d.size());
            std::vector<int> nxt(n);
            int c = cR[t];
            for (int j = 0; j < n; ++j) { int s = cur.d[n - 1 - j] + cur.d[j] + c; nxt[n - 1 - j] = s % b; c = s / b; }
            if (c != 1 - cR[t]) return false;
            if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * (b - 1));
            cur.d = std::move(nxt);
        }
        std::vector<int> exp = {wL0};
        exp.insert(exp.end(), cand.begin(), cand.end());
        exp.push_back(wR0);
        return cur.d == exp;
    }

    bool try_seam(int idx) {
        const State& st = arena[idx].st;
        int u = arena[idx].depth;
        int clo0 = (st.c_lo >> 0) & 1, clo1 = (st.c_lo >> 1) & 1, clo2 = (st.c_lo >> 2) & 1, clo3 = (st.c_lo >> 3) & 1;
        int chi0 = (st.c_hi >> 0) & 1, chi1 = (st.c_hi >> 1) & 1, chi2 = (st.c_hi >> 2) & 1, chi3 = (st.c_hi >> 3) & 1;
        int64_t p0 = st.pend0, p1 = st.pend1;
        int64_t B = b;

        auto run_test_len = [&](int ell0, int mid_v) -> bool {
            if (ell0 < 1) return false;
            std::vector<int> sig0(u);
            int ptr = idx;
            for (int i = u - 1; i >= 0; --i) { sig0[i] = arena[ptr].st.sig_last; ptr = arena[ptr].parent; }
            std::vector<int> c1(ell0);
            int c = cR[0];
            for (int j = 0; j < ell0; ++j) {
                int k = std::min(j, ell0 - 1 - j);
                int s = ((k < u) ? sig0[k] : 2 * mid_v) + c;
                c1[ell0 - 1 - j] = s % b; c = s / b;
            }
            if (c != 1 - cR[0]) return false;
            if (ovf[0] == 1) c1.insert(c1.begin(), cR[0] * (b - 1));
            BigBase cur{std::move(c1)};
            for (int t = 1; t < 4; ++t) {
                int n = static_cast<int>(cur.d.size());
                std::vector<int> nxt(n);
                int cc = cR[t];
                for (int j = 0; j < n; ++j) { int s = cur.d[n - 1 - j] + cur.d[j] + cc; nxt[n - 1 - j] = s % b; cc = s / b; }
                if (cc != 1 - cR[t]) return false;
                if (ovf[t] == 1) nxt.insert(nxt.begin(), cR[t] * (b - 1));
                cur.d = std::move(nxt);
            }
            if (static_cast<int>(cur.d.size()) != ell0 + 2 || cur.d[0] != wL0 || cur.d.back() != wR0) return false;
            std::vector<int> cand(cur.d.begin() + 1, cur.d.begin() + 1 + ell0);
            for (int i = 0; i < u; ++i) if (cand[i] + cand[ell0 - 1 - i] != sig0[i]) return false;
            if ((ell0 % 2 == 1) && cand[u] != mid_v) return false;
            if (verify_exact(cand)) { sol_C0 = std::move(cand); return true; }
            return false;
        };

        if (ovf[0] == 0) {
            // Rotation 0: ovf = {0, 1, 0, 1}
            // 1) O(1) Even seam filter (ell0 = 2*u)
            if (u >= 1 && clo0 == chi0 && clo1 == chi1) {
                int64_t s2 = 2 * p0 + clo2;
                if (s2 / B == chi2) {
                    int64_t m3 = s2 % B;
                    int64_t s3_ev = 2 * m3 + clo3;
                    if (s3_ev / B == chi3 && p1 + (s3_ev % B) == int64_t(st.sig_last) && run_test_len(2 * u, 0)) return true;
                }
            }
            // 2) O(1) Odd seam solver (ell0 = 2*u + 1): solves 7*mv == const over (cm2, cm3) in {0,1}^2
            for (int cm2 = 0; cm2 <= 1; ++cm2) {
                for (int cm3 = 0; cm3 <= 1; ++cm3) {
                    int64_t num = B * (4 * chi0 + 2 * chi1 + chi2 + chi3 + cm2)
                                - (2 * p0 + 4 * clo0 + 2 * clo1 + clo2 + cm2 + cm3);
                    if (num < 0 || (num % 7) != 0) continue;
                    int64_t mv = num / 7;
                    if (mv >= B) continue;
                    int64_t m1 = 2 * mv + clo0 - B * chi0;
                    if (m1 < 0 || m1 >= B) continue;
                    int64_t m2 = 2 * m1 + clo1 - B * chi1;
                    if (m2 < 0 || m2 >= B) continue;
                    int64_t s2 = p0 + m2;
                    int64_t r3 = s2 + clo2 - B * cm2;
                    int64_t l3 = s2 + cm2 - B * chi2;
                    if (r3 < 0 || r3 >= B || l3 < 0 || l3 >= B) continue;
                    int64_t s3 = l3 + r3;
                    int64_t r4 = s3 + clo3 - B * cm3;
                    int64_t l4 = s3 + cm3 - B * chi3;
                    if (r4 < 0 || r4 >= B || l4 != mv) continue;
                    if (u == 0 ? (p1 != wL0 || r4 != wR0) : (p1 + r4 != int64_t(st.sig_last))) continue;
                    if (run_test_len(2 * u + 1, static_cast<int>(mv))) return true;
                }
            }
        } else {
            // Rotation 1: ovf = {1, 0, 1, 0}
            // 1) O(1) Even seam filter (ell0 = 2*u)
            if (u >= 1 && clo0 == chi0) {
                int64_t s1 = 2 * p0 + clo1;
                if (s1 / B == chi1) {
                    int64_t m2 = s1 % B;
                    int64_t s2 = 2 * m2 + clo2;
                    if (s2 / B == chi2) {
                        int64_t m3 = s2 % B;
                        int64_t s3 = p1 + m3;
                        int64_t cm3 = (s3 + clo3) / B;
                        int64_t r4_ev = (s3 + clo3) % B;
                        int64_t l4_ev = (s3 + cm3) % B;
                        if ((s3 + cm3) / B == chi3 && l4_ev + r4_ev == int64_t(st.sig_last) && run_test_len(2 * u, 0)) return true;
                    }
                }
            }
            // 2) O(1) Odd seam solver (ell0 = 2*u + 1): solves 7*mv == const over (cm1, cm2, cm3a, cm3b) in {0,1}^4
            for (int cm1 = 0; cm1 <= 1; ++cm1) {
                for (int cm2 = 0; cm2 <= 1; ++cm2) {
                    for (int cm3a = 0; cm3a <= 1; ++cm3a) {
                        for (int cm3b = 0; cm3b <= 1; ++cm3b) {
                            int64_t num = B * (4 * chi0 + 2 * chi1 + 2 * cm1 + 2 * chi2 + cm3b)
                                        - (4 * p0 + 4 * clo0 + 2 * clo1 + 2 * cm1 + 2 * cm2 + cm3a);
                            if (num < 0 || (num % 7) != 0) continue;
                            int64_t mv = num / 7;
                            if (mv >= B) continue;
                            int64_t m1 = 2 * mv + clo0 - B * chi0;
                            if (m1 < 0 || m1 >= B) continue;
                            int64_t s1 = p0 + m1;
                            int64_t r2 = s1 + clo1 - B * cm1;
                            int64_t l2 = s1 + cm1 - B * chi1;
                            if (r2 < 0 || r2 >= B || l2 < 0 || l2 >= B) continue;
                            int64_t s2 = l2 + r2;
                            int64_t r3 = s2 + clo2 - B * cm2;
                            int64_t l3 = s2 + cm2 - B * chi2;
                            if (r3 < 0 || r3 >= B || l3 < 0 || l3 >= B) continue;
                            int64_t r4 = p1 + r3 + clo3 - B * cm3a;
                            int64_t m4 = 2 * l3 + cm3a - B * cm3b;
                            int64_t l4 = p1 + r3 + cm3b - B * chi3;
                            if (r4 < 0 || r4 >= B || l4 < 0 || l4 >= B || m4 != mv) continue;
                            if (u == 0 ? (l4 != wL0 || r4 != wR0) : (l4 + r4 != int64_t(st.sig_last))) continue;
                            if (run_test_len(2 * u + 1, static_cast<int>(mv))) return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    static inline uint64_t pack_state(const State& s) {
        return uint64_t(s.c_lo & 0xFu) | (uint64_t(s.c_hi & 0xFu) << 4) |
               (uint64_t(s.pend0) << 8) | (uint64_t(s.pend1) << 26) | (uint64_t(s.sig_last) << 44);
    }

    bool solve(GenFlatSet64& vis, int max_depth = 80, uint64_t max_arena = 600000ULL) {
        wL0 = cR[3] * (b - 1); wR0 = (1 - cR[3]) * (b - 1);
        State init{0, 0, 0, 0, 0};
        int pc = 0;
        for (int t = 0; t < 4; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) {
                if (pc == 0) init.pend0 = uint32_t(cR[t] * (b - 1));
                else init.pend1 = uint32_t(cR[t] * (b - 1));
                pc++;
            }
        }
        arena.clear();
        arena.push_back({init, -1, 0});
        if (try_seam(0)) return true;
        vis.ensure_capacity(max_arena);
        size_t qh = 0;
        while (qh < arena.size()) {
            if (arena.size() > max_arena) return false;
            int ci = static_cast<int>(qh++);
            Node cur = arena[ci];
            int u = cur.depth;
            if (u >= max_depth) continue;
            int req_sum = (u >= 1) ? int(cur.st.sig_last) : -1;
            if (u == 0) {
                for (int sig0 = 0; sig0 <= 2 * b - 2; ++sig0) {
                    State nxt = cur.st;
                    nxt.sig_last = uint32_t(sig0);
                    auto step_t = [&](auto& self, int t, int cL, int cR_d, int pidx, State st) -> bool {
                        if (t == 4) {
                            if (cL != wL0 || cR_d != wR0) return false;
                            if (!vis.insert(pack_state(st))) return false;
                            int ni = static_cast<int>(arena.size());
                            arena.push_back({st, ci, u + 1});
                            return try_seam(ni);
                        }
                        int sig = (t == 0) ? sig0 : (cL + cR_d);
                        int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                        int slo = sig + clo, nR = slo % b;
                        if (slo / b) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);
                        for (int cn = 0; cn <= 1; ++cn) {
                            int Lt = sig + cn - b * chi;
                            if (Lt < 0 || Lt >= b) continue;
                            State st2 = st;
                            if (cn) st2.c_hi |= (1u << t); else st2.c_hi &= ~(1u << t);
                            int nL, np = pidx;
                            if (ovf[t] == 0) nL = Lt;
                            else {
                                if (pidx == 0) { nL = int(st2.pend0); st2.pend0 = uint32_t(Lt); }
                                else { nL = int(st2.pend1); st2.pend1 = uint32_t(Lt); }
                                np++;
                            }
                            if (self(self, t + 1, nL, nR, np, st2)) return true;
                        }
                        return false;
                    };
                    if (step_t(step_t, 0, 0, 0, 0, nxt)) return true;
                }
            } else {
                int clo0 = (cur.st.c_lo >> 0) & 1, clo1 = (cur.st.c_lo >> 1) & 1;
                int clo2 = (cur.st.c_lo >> 2) & 1, clo3 = (cur.st.c_lo >> 3) & 1;
                int chi0 = (cur.st.c_hi >> 0) & 1, chi1 = (cur.st.c_hi >> 1) & 1;
                int chi2 = (cur.st.c_hi >> 2) & 1, chi3 = (cur.st.c_hi >> 3) & 1;
                int64_t p0 = cur.st.pend0, p1 = cur.st.pend1, B = b;

                auto try_sig0 = [&](int sig0, int forced_qa, int forced_qb) -> bool {
                    // For ovf={0,1,0,1}, forced_qa = qhi0, forced_qb = qhi2; the other two qhi bits are free in {0,1}.
                    // For ovf={1,0,1,0}, forced_qa = qhi1, forced_qb = qhi3; the other two qhi bits are free in {0,1}.
                    auto step_c = [&](auto& self, int t, int cL, int cR_d, int pidx, State st) -> bool {
                        if (t == 4) {
                            if (cL + cR_d != req_sum) return false;
                            if (!vis.insert(pack_state(st))) return false;
                            int ni = static_cast<int>(arena.size());
                            arena.push_back({st, ci, u + 1});
                            return try_seam(ni);
                        }
                        int sig = (t == 0) ? sig0 : (cL + cR_d);
                        int clo = (st.c_lo >> t) & 1, chi = (st.c_hi >> t) & 1;
                        int slo = sig + clo;
                        int qlo = slo / b, nR = slo - qlo * b;
                        if (qlo) st.c_lo |= (1u << t); else st.c_lo &= ~(1u << t);

                        int qhi_min = 0, qhi_max = 1;
                        if (ovf[0] == 0) {
                            if (t == 0) qhi_min = qhi_max = forced_qa;
                            else if (t == 2) qhi_min = qhi_max = forced_qb;
                        } else {
                            if (t == 1) qhi_min = qhi_max = forced_qa;
                            else if (t == 3) qhi_min = qhi_max = forced_qb;
                        }
                        for (int qhi = qhi_min; qhi <= qhi_max; ++qhi) {
                            int Lt = sig + qhi - b * chi;
                            if (Lt < 0 || Lt >= b) continue;
                            State st2 = st;
                            if (qhi) st2.c_hi |= (1u << t); else st2.c_hi &= ~(1u << t);
                            int nL, np = pidx;
                            if (ovf[t] == 0) nL = Lt;
                            else {
                                if (pidx == 0) { nL = int(st2.pend0); st2.pend0 = uint32_t(Lt); }
                                else { nL = int(st2.pend1); st2.pend1 = uint32_t(Lt); }
                                np++;
                            }
                            if (self(self, t + 1, nL, nR, np, st2)) return true;
                        }
                        return false;
                    };
                    State st = cur.st;
                    st.sig_last = uint32_t(sig0);
                    return step_c(step_c, 0, 0, 0, 0, st);
                };

                if (ovf[0] == 0) {
                    int64_t base_num = int64_t(req_sum) - (2 * p0 + p1 + 2 * clo0 + 2 * clo1 + clo2 + clo3)
                                     + B * (2 * chi0 + chi2);
                    for (int M = 0; M <= 6; ++M) {
                        int64_t v = base_num + B * M;
                        if (v < 0) continue;
                        int r = int(v & 3); // uniquely forced 2*qhi0 + qhi2 in {0..3}!
                        int64_t sig0 = (v - r) >> 2;
                        if (sig0 < 0 || sig0 > 2 * B - 2) continue;
                        if (try_sig0(int(sig0), (r >> 1) & 1, r & 1)) return true;
                    }
                } else {
                    int64_t base_num = int64_t(req_sum) - (4 * p0 + 2 * p1 + 4 * clo0 + 2 * clo1 + 2 * clo2 + clo3)
                                     + B * (2 * chi1 + chi3);
                    for (int M = 0; M <= 9; ++M) {
                        int64_t v = base_num + B * M;
                        if (v < 0) continue;
                        int r = int(v & 3); // uniquely forced 2*qhi1 + qhi3 in {0..3}!
                        int64_t sig0 = (v - r) >> 2;
                        if (sig0 < 0 || sig0 > 2 * B - 2) continue;
                        if (try_sig0(int(sig0), (r >> 1) & 1, r & 1)) return true;
                    }
                }
            }
        }
        return false;
    }
};

static std::string fmt_colon(const std::vector<int>& v) {
    std::string s;
    for (size_t i = 0; i < v.size(); ++i) { if (i) s += ":"; s += std::to_string(v[i]); }
    return s;
}

int main(int argc, char** argv) {
    int min_base = 2, max_base = 1500;
    int outer_depth = 400, center_depth = 500;
    uint64_t outer_arena = 2000000ULL, center_arena = 600000ULL;
    unsigned threads = std::max(1u, std::thread::hardware_concurrency());
    bool print_certs = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--min-base" && i + 1 < argc) min_base = std::atoi(argv[++i]);
        else if (a == "--max-base" && i + 1 < argc) max_base = std::atoi(argv[++i]);
        else if (a == "--outer-depth" && i + 1 < argc) outer_depth = std::atoi(argv[++i]);
        else if (a == "--center-depth" && i + 1 < argc) center_depth = std::atoi(argv[++i]);
        else if (a == "--outer-arena" && i + 1 < argc) outer_arena = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--center-arena" && i + 1 < argc) center_arena = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--threads" && i + 1 < argc) threads = unsigned(std::max(1, std::atoi(argv[++i])));
        else if (a == "--print-certs") print_certs = true;
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: " << argv[0] << " [--min-base A] [--max-base B] [--outer-depth D1] [--center-depth D2] "
                      << "[--outer-arena N] [--center-arena N] [--threads T] [--print-certs]\n";
            return 0;
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Multi-Threaded O(1)-Per-Layer Period-2 Family Sweep on b = 24*t + 2 in ["
              << min_base << ".." << max_base << "] (threads=" << threads << ") ===\n";

    std::vector<int> cands;
    int start_b = 2;
    while (start_b < min_base) start_b += 24;
    for (int b = start_b; b <= max_base; b += 24) {
        if ((b - 1) % 3 == 0) continue;
        cands.push_back(b);
    }

    struct Row { bool proved = false, outer_only = false; std::string line; int b = 0; };
    std::vector<Row> rows(cands.size());
    std::atomic<size_t> idx{0}, done_cnt{0};
    std::mutex log_mtx;

    auto worker = [&]() {
        GenFlatSet64 outer_vis, center_vis;
        FastP2Outer oa;
        oa.arena.reserve(std::min<uint64_t>(outer_arena + 16, 4000000ULL));
        FastP4Center ca;
        ca.arena.reserve(std::min<uint64_t>(center_arena + 16, 4000000ULL));
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= cands.size()) return;
            int b = cands[i];
            oa.b = b;
            oa.sol_P0.clear(); oa.sol_S0.clear(); oa.sol_P1.clear(); oa.sol_S1.clear();
            bool o_ok = oa.solve(outer_vis, outer_depth, outer_arena);
            size_t dc = done_cnt.fetch_add(1) + 1;
            if (!o_ok) {
                if (cands.size() >= 100 && (dc % 50 == 0 || dc == cands.size())) {
                    std::lock_guard<std::mutex> lk(log_mtx);
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cerr << "  [p2 progress] " << dc << "/" << cands.size() << " bases checked (" << int(el) << "s)\n" << std::flush;
                }
                continue;
            }

            bool c_ok = false;
            int rot_used = 0;
            std::vector<int> C0;
            ca.b = b; ca.cR = {0, 1, 0, 1}; ca.ovf = {0, 1, 0, 1}; ca.sol_C0.clear();
            if (ca.solve(center_vis, center_depth, center_arena)) { c_ok = true; rot_used = 0; C0 = ca.sol_C0; }
            else {
                ca.b = b; ca.cR = {1, 0, 1, 0}; ca.ovf = {1, 0, 1, 0}; ca.sol_C0.clear();
                if (ca.solve(center_vis, center_depth, center_arena)) { c_ok = true; rot_used = 1; C0 = ca.sol_C0; }
            }
            std::ostringstream oss;
            if (!c_ok) {
                oss << "[Outer ONLY] Base " << std::setw(5) << b << " (b-1=" << (b - 1) << ") | m=" << oa.sol_P0.size() << "\n";
                rows[i] = {false, true, oss.str(), b};
                continue;
            }
            const auto& P = (rot_used == 0) ? oa.sol_P0 : oa.sol_P1;
            const auto& S = (rot_used == 0) ? oa.sol_S0 : oa.sol_S1;
            int wL = (rot_used == 0) ? (b - 1) : 0;
            int wR = (b - 1) - wL;
            oss << "[PROVED] Base " << std::setw(5) << b
                << " (t=" << std::setw(4) << (b / 24) << ", b-1=" << std::setw(5) << (b - 1) << ", b/2=" << std::setw(5) << (b / 2) << ")"
                << " | m=" << std::setw(4) << P.size()
                << " | ell0=" << std::setw(4) << C0.size()
                << " | wL=" << wL << ", wR=" << wR << "\n";
            if (print_certs) {
                oss << "  CERT_B=" << b << "|P0=" << fmt_colon(P) << "\n"
                    << "  CERT_B=" << b << "|C0=" << fmt_colon(C0) << "\n"
                    << "  CERT_B=" << b << "|S0=" << fmt_colon(S) << "\n";
            }
            rows[i] = {true, false, oss.str(), b};
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    std::vector<int> hit_bases;
    int outer_only_cnt = 0;
    for (const auto& r : rows) {
        if (r.proved) { hit_bases.push_back(r.b); std::cout << r.line; }
        else if (r.outer_only) { outer_only_cnt++; std::cout << r.line; }
    }
    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "------------------------------------------------------------------------\n";
    std::cout << "Found " << hit_bases.size() << " proved p1=2 bases (+" << outer_only_cnt << " outer-only) in ["
              << min_base << ".." << max_base << "] in " << std::fixed << std::setprecision(1) << ms << " ms:\n  ";
    for (size_t i = 0; i < hit_bases.size(); ++i) std::cout << (i ? ", " : "") << hit_bases[i];
    std::cout << "\n";
    return 0;
}
