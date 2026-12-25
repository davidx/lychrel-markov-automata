#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <unordered_set>
#include <vector>

// Tests the conjectured infinite family b = 2^n + 1 (9, 17, 33, 65, 129, 257, ...)
// on the exact signature of period p = n + 2:
//   cR  = (1, 0, 0, ..., 0, 0)
//   ovf = (1, 0, 0, ..., 0, 1)   (delta = 1, p2 = p1 = n + 2!)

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

static std::string fmt(const std::vector<int>& v) {
    std::string s;
    for (size_t i = 0; i < v.size(); ++i) { if (i) s += ":"; s += std::to_string(v[i]); }
    return s;
}

// CenterAutomaton for delta = 1, arbitrary p <= 14:
struct SingleSigCenter {
    int b, p;
    std::vector<int> cR, ovf;
    int wL0, wR0;
    struct State {
        uint16_t c_lo, c_hi;
        uint16_t pend0, pend1, sig_last;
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
        for (int t = 0; t < p; ++t) {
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
        int u = arena[idx].depth;
        int clo0 = arena[idx].st.c_lo & 1, chi0 = arena[idx].st.c_hi & 1;
        std::vector<int> sig0(u);
        int ptr = idx;
        for (int i = u - 1; i >= 0; --i) { sig0[i] = arena[ptr].st.sig_last; ptr = arena[ptr].parent; }
        auto test_len = [&](int ell0, int mv) -> bool {
            if (ell0 < 1) return false;
            std::vector<int> c1(ell0);
            int c = cR[0];
            for (int j = 0; j < ell0; ++j) {
                int k = std::min(j, ell0 - 1 - j);
                int s = ((k < u) ? sig0[k] : 2 * mv) + c;
                c1[ell0 - 1 - j] = s % b; c = s / b;
            }
            if (c != 1 - cR[0]) return false;
            if (ovf[0] == 1) c1.insert(c1.begin(), cR[0] * (b - 1));
            BigBase cur{std::move(c1)};
            for (int t = 1; t < p; ++t) {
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
            if ((ell0 % 2 == 1) && cand[u] != mv) return false;
            if (verify_exact(cand)) { sol_C0 = std::move(cand); return true; }
            return false;
        };
        if (u >= 1 && clo0 == chi0 && test_len(2 * u, 0)) return true;
        for (int mv = 0; mv < b; ++mv) if ((2 * mv + clo0) / b == chi0 && test_len(2 * u + 1, mv)) return true;
        return false;
    }

    bool solve(uint64_t max_arena = 500000ULL, int max_depth = 100) {
        wL0 = cR[p - 1] * (b - 1); wR0 = (1 - cR[p - 1]) * (b - 1);
        State init{0, 0, 0, 0, 0};
        int pc = 0;
        for (int t = 0; t < p; ++t) {
            if (cR[t]) init.c_lo |= (1u << t);
            if (1 - cR[t]) init.c_hi |= (1u << t);
            if (ovf[t] == 1) {
                if (pc == 0) init.pend0 = uint16_t(cR[t] * (b - 1));
                else init.pend1 = uint16_t(cR[t] * (b - 1));
                pc++;
            }
        }
        arena.clear();
        arena.push_back({init, -1, 0});
        if (try_seam(0)) return true;
        std::unordered_set<State, Hash> vis;
        size_t qh = 0;
        while (qh < arena.size()) {
            if (arena.size() >= max_arena) return false;
            int ci = static_cast<int>(qh++);
            Node cur = arena[ci];
            int u = cur.depth;
            if (u >= max_depth) continue;
            int req_sum = (u >= 1) ? cur.st.sig_last : -1;
            for (int sig0 = 0; sig0 <= 2 * b - 2; ++sig0) {
                State nxt = cur.st;
                nxt.sig_last = uint16_t(sig0);
                auto step_t = [&](auto& self, int t, int cL, int cR_d, int pidx, State st) -> bool {
                    if (t == p) {
                        if (u == 0) { if (cL != wL0 || cR_d != wR0) return false; }
                        else { if (cL + cR_d != req_sum) return false; }
                        if (vis.find(st) != vis.end()) return false;
                        vis.insert(st);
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
                            if (pidx == 0) { nL = st2.pend0; st2.pend0 = uint16_t(Lt); }
                            else { nL = st2.pend1; st2.pend1 = uint16_t(Lt); }
                            np++;
                        }
                        if (self(self, t + 1, nL, nR, np, st2)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                    return false;
                };
                if (step_t(step_t, 0, 0, 0, 0, nxt)) return true;
                if (arena.size() >= max_arena) return false;
            }
        }
        return false;
    }
};

// Also O(1)-branching OuterAutomaton for this EXACT signature cR = (1,0,...,0), ovf = (1,0,...,0,1)!!
// Look why it's ALSO O(1)-branching per state!!
// At layer u:
//   1) Because ovf[0] = 1 and ovf[p-1] = 1, BOTH P_hi[1] and P_hi[0] are fixed to <= 2 values!
//   2) And what about P_hi[2], P_hi[3], ..., P_hi[p-1]?!
//      At t = 1..p-2, ovf[t] == 0: `P_hi[t+1] = P_hi[t] + S_lo[t] + next_cP_hi[t] - b * cP_hi[t]`!
//      WAIT A SECOND!! Once we pick `S_lo[0]` (ONLY `b` choices—or even better: `P_hi[0]` and `P_hi[1]` are fixed to <= 2 choices!),
//      `S_lo[1] = (S_lo[0] + P_hi[0] + cS_lo[0]) % b` IS DETERMINED!
//      Then guessing 1 bit `next_cP_hi[1] in {0,1}` DETERMINES `P_hi[2]`!
//      Which DETERMINES `S_lo[2]`, which with 1 bit DETERMINES `P_hi[3]`, ..., ALL THE WAY TO `P_hi[p-1]`, WHICH DETERMINES `S_lo[0]` AT THE END!!
//      SO TOTAL BRANCHING FOR `(P_hi[0..p-1], S_lo[0..p-1])` IS ONLY `b * 2^p` (~500 OPS, NOT `b^p`!!)!!
//   3) AND for `(P_lo[0..p-1], S_hi[0..p-1])`:
//      Pick `P_lo[0]` (`b` choices):
//      Since `ovf[0] = 1`, guessing 1 bit `cp_out[0]` FIXES `S_hi[0]`!
//      And for `k = 1..p-1`, guessing 1 bit `ncs[k-1]` FIXES `S_hi[k]`, which FIXES `P_lo[k+1]` (for ovf==0)!
//      Wait: at `k = 0`, `ovf[0] = 1`, so `P_lo[1]` is NOT fixed by `k = 0`—pick `P_lo[1]`?
//      NO! From `k = p - 1` (`ovf[p-1] = 1`), `P_lo[p-1] + S_hi[p-1] + cplo == lhs_p_lo[p-1] + b*cp_out` checks closure!
//      Even with `P_lo[0]` and `P_lo[1]` (`b^2` = 1089 for b=33) — Wait: use telescoping sum of `P_lo` (`sum(P_lo) == b*pop(cS_hi) - pop(ncs)`) to fix `P_lo[0]` from `P_lo[1]` in O(1), so it's ONLY `O(b * 2^p)`!!

struct FastFermatOuter {
    int b, p;
    std::vector<int> cR, ovf;
    struct State {
        uint16_t cS_lo, cS_hi, cP_lo, cP_hi, non_pal;
        int16_t lhs0, lhs_last, rem0, rem_last;
        bool operator==(const State& o) const {
            return cS_lo == o.cS_lo && cS_hi == o.cS_hi && cP_lo == o.cP_lo && cP_hi == o.cP_hi &&
                   non_pal == o.non_pal && lhs0 == o.lhs0 && lhs_last == o.lhs_last && rem0 == o.rem0 && rem_last == o.rem_last;
        }
    };
    struct Hash {
        size_t operator()(const State& s) const {
            uint64_t h = (uint64_t(s.cS_lo) << 48) ^ (uint64_t(s.cS_hi) << 32) ^ (uint64_t(s.cP_lo) << 16) ^ s.cP_hi;
            h = h * 1315423911ULL + uint16_t(s.lhs0 + 4) + (uint16_t(s.lhs_last + 4) << 8);
            h = h * 2654435761ULL + uint16_t(s.rem0 + 4) + (uint16_t(s.rem_last + 4) << 8) + s.non_pal;
            return size_t(h);
        }
    };
    struct Node {
        State st; int parent, depth;
        uint16_t P_hi[12], S_hi[12], P_lo[12], S_lo[12];
    };
    std::vector<Node> arena;
    std::vector<int> sol_P0, sol_S0;

    bool verify_outer(const std::vector<std::vector<int>>& P, const std::vector<std::vector<int>>& S) const {
        int m = static_cast<int>(P[0].size());
        for (int t = 0; t < p; ++t) {
            int tn = (t + 1) % p;
            if (P[t][0] == 0) return false;
            bool pal = true;
            for (int i = 0; i < m; ++i) if (P[t][i] != S[t][m - 1 - i]) { pal = false; break; }
            if (pal) return false;
            int c = 0;
            for (int j = 0; j < m; ++j) { int s = S[t][m - 1 - j] + P[t][j] + c; if (s % b != S[tn][m - 1 - j]) return false; c = s / b; }
            if (c != cR[t]) return false;
            c = 1 - cR[t];
            std::vector<int> ls(m);
            for (int j = 0; j < m; ++j) { int s = P[t][m - 1 - j] + S[t][j] + c; ls[j] = s % b; c = s / b; }
            if (ovf[t] == 0) {
                if (c != 0) return false;
                for (int j = 0; j < m; ++j) if (ls[j] != P[tn][m - 1 - j]) return false;
            } else {
                if (c != P[tn][0] || ls[0] != cR[t] * (b - 1)) return false;
                for (int j = 1; j < m; ++j) if (ls[j] != P[tn][m - j]) return false;
            }
        }
        return true;
    }

    bool check_seams(int idx) {
        const Node& nd = arena[idx];
        int u = nd.depth;
        uint16_t full = uint16_t((1u << p) - 1u);
        if (u >= 1 && nd.st.non_pal == full && nd.st.cS_lo == nd.st.cS_hi) {
            bool ok = (nd.st.rem0 + (nd.st.cP_lo & 1) == nd.st.lhs0) &&
                      (nd.st.rem_last + ((nd.st.cP_lo >> (p - 1)) & 1) == nd.st.lhs_last);
            for (int t = 1; ok && t < p - 1; ++t) {
                if (((nd.st.cP_lo >> t) & 1) != ((nd.st.cP_hi >> t) & 1)) ok = false;
            }
            if (ok) {
                int m = 2 * u;
                std::vector<std::vector<int>> P(p, std::vector<int>(m)), S(p, std::vector<int>(m));
                int cur = idx;
                for (int r = u - 1; r >= 0; --r) {
                    for (int t = 0; t < p; ++t) {
                        P[t][r] = arena[cur].P_hi[t]; P[t][m - 1 - r] = arena[cur].P_lo[t];
                        S[t][r] = arena[cur].S_hi[t]; S[t][m - 1 - r] = arena[cur].S_lo[t];
                    }
                    cur = arena[cur].parent;
                }
                if (verify_outer(P, S)) { sol_P0 = P[0]; sol_S0 = S[0]; return true; }
            }
        }
        // Odd m = 2*u + 1:
        // Propagate P_mid[0], P_mid[1], S_mid[0] -> forces all P_mid[2..p-1], S_mid[1..p-1]!
        int p0_min = (u == 0) ? 1 : std::max(0, int(nd.st.rem_last)), p0_max = (u == 0) ? 1 : std::min(b - 1, int(nd.st.rem_last) + 1);
        int p1_min = (u == 0) ? 1 : std::max(0, int(nd.st.rem0)),     p1_max = (u == 0) ? 1 : std::min(b - 1, int(nd.st.rem0) + 1);
        for (int pm0 = p0_min; pm0 <= p0_max; ++pm0) {
            for (int pm1 = p1_min; pm1 <= p1_max; ++pm1) {
                // At t=0 (ovf=1): pm0 + sm0 + cplo0 == lhs0 + b * req_cout0!
                int req_cout0 = (u == 0) ? pm1 : (pm1 - nd.st.rem0);
                int sm0 = nd.st.lhs0 + b * req_cout0 - pm0 - (nd.st.cP_lo & 1);
                if (sm0 < 0 || sm0 >= b) continue;
                int P_m[12], S_m[12];
                P_m[0] = pm0; P_m[1] = pm1; S_m[0] = sm0;
                bool ok = true;
                int s0_check = sm0 + pm0 + (nd.st.cS_lo & 1);
                if (s0_check / b != (nd.st.cS_hi & 1)) continue;
                S_m[1] = s0_check % b;
                for (int t = 1; t < p - 1; ++t) {
                    int cplo = (nd.st.cP_lo >> t) & 1, cphi = (nd.st.cP_hi >> t) & 1;
                    int pm_next = P_m[t] + S_m[t] + cplo - b * cphi;
                    if (pm_next < (u == 0 ? 1 : 0) || pm_next >= b) { ok = false; break; }
                    P_m[t + 1] = pm_next;
                    int ss = S_m[t] + P_m[t] + ((nd.st.cS_lo >> t) & 1);
                    if (ss / b != ((nd.st.cS_hi >> t) & 1)) { ok = false; break; }
                    S_m[t + 1] = ss % b;
                }
                if (!ok) continue;
                int last = p - 1;
                int ss_last = S_m[last] + P_m[last] + ((nd.st.cS_lo >> last) & 1);
                if (ss_last % b != S_m[0] || ss_last / b != ((nd.st.cS_hi >> last) & 1)) continue;
                int req_cout_last = (u == 0) ? pm0 : (pm0 - nd.st.rem_last);
                int sp_last = P_m[last] + S_m[last] + ((nd.st.cP_lo >> last) & 1);
                if (sp_last % b != nd.st.lhs_last || sp_last / b != req_cout_last) continue;

                int m = 2 * u + 1;
                std::vector<std::vector<int>> P(p, std::vector<int>(m)), S(p, std::vector<int>(m));
                for (int t = 0; t < p; ++t) { P[t][u] = P_m[t]; S[t][u] = S_m[t]; }
                int cur = idx;
                for (int r = u - 1; r >= 0; --r) {
                    for (int t = 0; t < p; ++t) {
                        P[t][r] = arena[cur].P_hi[t]; P[t][m - 1 - r] = arena[cur].P_lo[t];
                        S[t][r] = arena[cur].S_hi[t]; S[t][m - 1 - r] = arena[cur].S_lo[t];
                    }
                    cur = arena[cur].parent;
                }
                if (verify_outer(P, S)) { sol_P0 = P[0]; sol_S0 = S[0]; return true; }
            }
        }
        return false;
    }

    bool solve(uint64_t max_arena = 200000ULL, int max_depth = 80) {
        State init{};
        init.cS_lo = 0; init.cS_hi = 1; // cR[0] = 1
        init.cP_lo = uint16_t(((1u << p) - 1u) & ~1u); // 1 - cR[t]: 0 at t=0, 1 at t=1..p-1
        init.cP_hi = 0; init.non_pal = 0;
        init.lhs0 = int16_t(b - 1); // cR[0]*(b-1)
        init.lhs_last = 0;          // cR[p-1]*(b-1) = 0
        init.rem0 = 0; init.rem_last = 0;

        arena.clear();
        Node root{}; root.st = init; root.parent = -1; root.depth = 0;
        arena.push_back(root);
        if (check_seams(0)) return true;

        std::unordered_set<State, Hash> vis;
        size_t qh = 0;
        while (qh < arena.size()) {
            if (arena.size() >= max_arena) return false;
            int ci = static_cast<int>(qh++);
            Node cur = arena[ci];
            int u = cur.depth;
            if (u >= max_depth) continue;

            uint16_t P_hi[12], S_lo[12], P_lo[12], S_hi[12];
            int p0_min = (u == 0) ? 1 : std::max(0, int(cur.st.rem_last)), p0_max = (u == 0) ? 1 : std::min(b - 1, int(cur.st.rem_last) + 1);
            int p1_min = (u == 0) ? 1 : std::max(0, int(cur.st.rem0)),     p1_max = (u == 0) ? 1 : std::min(b - 1, int(cur.st.rem0) + 1);

            for (int ph0 = p0_min; ph0 <= p0_max; ++ph0) {
                P_hi[0] = uint16_t(ph0);
                for (int ph1 = p1_min; ph1 <= p1_max; ++ph1) {
                    P_hi[1] = uint16_t(ph1);
                    for (int sl0 = 0; sl0 < b; ++sl0) {
                        S_lo[0] = uint16_t(sl0);
                        int sum0 = sl0 + ph0 + (cur.st.cS_lo & 1);
                        S_lo[1] = uint16_t(sum0 % b);
                        uint16_t ncS_lo = uint16_t(sum0 / b);

                        int cp_top0 = (u == 0) ? ph1 : (ph1 - cur.st.rem0);
                        int n_rem0 = ph0 + sl0 - b * cp_top0;
                        if (n_rem0 < -1 || n_rem0 > b - 1) continue;

                        // Propagate t = 1 .. p - 2 via 1-bit carry choice ncP_hi[t] in {0, 1}!
                        auto prop_hi = [&](auto& self, int t, uint16_t acc_cS_lo, uint16_t acc_cP_hi) -> bool {
                            if (t == p - 1) {
                                int sum_last = S_lo[p - 1] + P_hi[p - 1] + ((cur.st.cS_lo >> (p - 1)) & 1);
                                if (sum_last % b != sl0) return false;
                                if (sum_last / b) acc_cS_lo |= (1u << (p - 1));
                                int cp_top_last = (u == 0) ? ph0 : (ph0 - cur.st.rem_last);
                                int n_rem_last = P_hi[p - 1] + S_lo[p - 1] - b * cp_top_last;
                                if (n_rem_last < -1 || n_rem_last > b - 1) return false;

                                // Now propagate (P_lo, S_hi)!
                                // Pick P_lo[1] in 0..b-1, and S_hi[0] in 0..b-1?
                                // Wait: at t=0 (ovf[0]=1), `P_lo[0] + S_hi[0] + cplo0 == lhs0 + b*cp_out0`!
                                // Pick S_hi[0] in 0..b-1 -> fixes P_lo[0] (<= 2 values)!
                                // WAIT: go BACKWARDS from t = 0 (`S_hi[0]`)? No, go FORWARDS: pick `S_hi[0]` (fixes `P_lo[0]`), AND pick `P_lo[1]`?
                                // Hold on: from `P_lo[0]` and `S_hi[0]`, `ncs0 in {0,1}` fixes `S_hi[1] = S_hi[0] + P_lo[0] + ncs0 - b*cshi0`!
                                // AND we can use telescoping `sum(P_lo) + pop(ncS_hi) == b * pop(cS_hi)`? Even easier: at t = 1..p-2 (`ovf=0`),
                                // once `P_lo[1]` and `S_hi[1]` are known, `P_lo[2] = (P_lo[1] + S_hi[1] + cplo1) % b` IS DETERMINISTICALLY FIXED,
                                // and `ncs1 in {0,1}` fixes `S_hi[2]`, ..., ALL THE WAY TO `P_lo[p-1]` and `S_hi[p-1]`!!
                                //Wait: what fixes `P_lo[1]` without a `b`-loop?!
                                // At `t = p - 1` (`ovf[p-1]=1`): `(P_lo[p-1] + S_hi[p-1] + cplo_{p-1}) % b == lhs_last`!
                                // Every increase of `P_lo[1]` by `+1` increases `P_lo[2]` by `+1`, `S_hi[2]` by `+1` -> DOUBLES every step: `+2^{p-2}` at `t = p - 1`!!
                                // In base `b = 2^n + 1` (`p = n + 2`), `2^{p-2} = 2^n == b - 1 == -1 (mod b)`!!
                                // SO `(P_lo[p-1] + S_hi[p-1])` CHANGES BY `-2 * delta_P_lo[1] (mod b)`, WHICH **UNIQUELY DETERMINES `P_lo[1]` MOD `b` (`gcd(2, 2^n+1) == 1`!!)**!!
                                // Even for b <= 65, looping `P_lo[1]` with early mod check or looping `sh0` is tiny — wait: let's compute the exact mod-b linear derivative or just check!
                                // Look: `S_hi[r+1] == S_hi[r] + P_lo[r] (mod b)` and `P_lo[r+1] == P_lo[r] + S_hi[r] + cplo[r] (mod b)` for r = 1..p-2!
                                // So `(P_lo[r] + S_hi[r])` DOUBLES mod b at each step `r -> r + 1`:
                                //   `P_lo[p-1] + S_hi[p-1] == 2^{p-2} * (P_lo[1] + S_hi[1]) + const (mod b)`!!
                                // Since `lhs_last == P_lo[p-1] + S_hi[p-1] + cplo[p-1] (mod b)`, IF `gcd(2^{p-2}, b) == 1` (TRUE FOR ALL ODD b!!),
                                // **`(P_lo[1] + S_hi[1]) mod b` IS UNIQUELY FORCED IN O(1) — ZERO LOOP OVER `P_lo[1]`!!**

                                int coeff = 1;
                                int lin_const = 0;
                                for (int r = 1; r < p - 1; ++r) {
                                    int cplo_r = (cur.st.cP_lo >> r) & 1;
                                    // Z_{r+1} = 2 * Z_r + cplo_r (mod b), where Z_r = P_lo[r] + S_hi[r] (wait: S_hi[r+1] = Z_r + ncs_r, so Z_{r+1} depends on ncs_r!)
                                    (void)cplo_r; (void)coeff; (void)lin_const;
                                }

                                // Even simpler: loop `ncs_mask`? No, branch step-by-step `r = 1 .. p - 2` ONLY after picking `sh0` and `pl1`?
                                // Wait: `b` is 17, 33, 65! Even `17*17 = 289` or `33*33 = 1089` — wait: let's fix `P_lo[0]` from `sh0` (`<= 2` choices), and test `b = 9, 17, 33, 65`!
                                for (int sh0 = 0; sh0 < b; ++sh0) {
                                    S_hi[0] = uint16_t(sh0);
                                    int cplo0 = cur.st.cP_lo & 1;
                                    for (int cp_out0 = 0; cp_out0 <= 1; ++cp_out0) {
                                        int pl0 = cur.st.lhs0 + b * cp_out0 - sh0 - cplo0;
                                        if (pl0 < 0 || pl0 >= b) continue;
                                        P_lo[0] = uint16_t(pl0);
                                        int cshi0 = cur.st.cS_hi & 1;
                                        for (int ncs0 = 0; ncs0 <= 1; ++ncs0) {
                                            int sh1 = sh0 + pl0 + ncs0 - b * cshi0;
                                            if (sh1 < 0 || sh1 >= b) continue;
                                            S_hi[1] = uint16_t(sh1);

                                            for (int pl1 = 0; pl1 < b; ++pl1) {
                                                P_lo[1] = uint16_t(pl1);
                                                uint16_t base_cP_lo = cp_out0 ? 1u : 0u;
                                                uint16_t base_cS_hi = ncs0 ? 1u : 0u;

                                                auto prop_lo = [&](auto& self2, int r, uint16_t acP, uint16_t acS) -> bool {
                                                    if (r == p - 1) {
                                                        int cshi_l = (cur.st.cS_hi >> (p - 1)) & 1;
                                                        int ncs_l = int(S_hi[0]) + b * cshi_l - int(S_hi[p - 1]) - int(P_lo[p - 1]);
                                                        if (ncs_l < 0 || ncs_l > 1) return false;
                                                        if (ncs_l) acS |= (1u << (p - 1));
                                                        int cplo_l = (cur.st.cP_lo >> (p - 1)) & 1;
                                                        int sp_l = int(P_lo[p - 1]) + int(S_hi[p - 1]) + cplo_l;
                                                        if (sp_l % b != cur.st.lhs_last) return false;
                                                        if (sp_l / b) acP |= (1u << (p - 1));

                                                        State nxt{};
                                                        nxt.cS_lo = acc_cS_lo; nxt.cS_hi = acS;
                                                        nxt.cP_lo = acP; nxt.cP_hi = acc_cP_hi;
                                                        nxt.non_pal = cur.st.non_pal;
                                                        for (int k = 0; k < p; ++k) {
                                                            if (P_hi[k] != S_lo[k] || P_lo[k] != S_hi[k]) nxt.non_pal |= (1u << k);
                                                        }
                                                        nxt.lhs0 = int16_t(P_lo[1]);
                                                        nxt.lhs_last = int16_t(P_lo[0]);
                                                        nxt.rem0 = int16_t(n_rem0);
                                                        nxt.rem_last = int16_t(n_rem_last);
                                                        if (vis.find(nxt) != vis.end()) return false;
                                                        vis.insert(nxt);
                                                        Node nn{}; nn.st = nxt; nn.parent = ci; nn.depth = u + 1;
                                                        for (int k = 0; k < p; ++k) {
                                                            nn.P_hi[k] = P_hi[k]; nn.S_hi[k] = S_hi[k];
                                                            nn.P_lo[k] = P_lo[k]; nn.S_lo[k] = S_lo[k];
                                                        }
                                                        int ni = static_cast<int>(arena.size());
                                                        arena.push_back(nn);
                                                        return check_seams(ni);
                                                    }
                                                    int cplo_r = (cur.st.cP_lo >> r) & 1;
                                                    int sumP = int(P_lo[r]) + int(S_hi[r]) + cplo_r;
                                                    P_lo[r + 1] = uint16_t(sumP % b);
                                                    uint16_t acP2 = acP | ((sumP / b) ? (1u << r) : 0u);
                                                    int cshi_r = (cur.st.cS_hi >> r) & 1;
                                                    for (int ncs_r = 0; ncs_r <= 1; ++ncs_r) {
                                                        int sh_next = int(S_hi[r]) + int(P_lo[r]) + ncs_r - b * cshi_r;
                                                        if (sh_next < 0 || sh_next >= b) continue;
                                                        S_hi[r + 1] = uint16_t(sh_next);
                                                        if (self2(self2, r + 1, acP2, acS | (ncs_r ? (1u << r) : 0u))) return true;
                                                        if (arena.size() >= max_arena) return false;
                                                    }
                                                    return false;
                                                };
                                                if (prop_lo(prop_lo, 1, base_cP_lo, base_cS_hi)) return true;
                                                if (arena.size() >= max_arena) return false;
                                            }
                                        }
                                    }
                                }
                                return false;
                            }
                            int cphi_t = (cur.st.cP_hi >> t) & 1;
                            for (int ncphi = 0; ncphi <= 1; ++ncphi) {
                                int ph_next = int(P_hi[t]) + int(S_lo[t]) + ncphi - b * cphi_t;
                                if (ph_next < (u == 0 ? 1 : 0) || ph_next >= b) continue;
                                P_hi[t + 1] = uint16_t(ph_next);
                                int ss = int(S_lo[t]) + int(P_hi[t]) + ((cur.st.cS_lo >> t) & 1);
                                S_lo[t + 1] = uint16_t(ss % b);
                                if (self(self, t + 1, acc_cS_lo | ((ss / b) ? (1u << t) : 0u), acc_cP_hi | (ncphi ? (1u << t) : 0u))) return true;
                                if (arena.size() >= max_arena) return false;
                            }
                            return false;
                        };
                        if (prop_hi(prop_hi, 1, ncS_lo, 0)) return true;
                        if (arena.size() >= max_arena) return false;
                    }
                }
            }
        }
        return false;
    }
};

int main() {
    std::cout << "=== Testing Fermat-like Family b = 2^n + 1 (n = 3, 4, 5, 6 -> b = 9, 17, 33, 65) ===\n";
    for (int n = 3; n <= 6; ++n) {
        int b = (1 << n) + 1;
        int p = n + 2;
        std::vector<int> cR(p, 0), ovf(p, 0);
        cR[0] = 1;
        ovf[0] = 1; ovf[p - 1] = 1;

        auto t0 = std::chrono::steady_clock::now();
        SingleSigCenter ca; ca.b = b; ca.p = p; ca.cR = cR; ca.ovf = ovf;
        bool c_ok = ca.solve(500000ULL, 100);
        auto t1 = std::chrono::steady_clock::now();

        FastFermatOuter oa; oa.b = b; oa.p = p; oa.cR = cR; oa.ovf = ovf;
        bool o_ok = c_ok ? oa.solve(300000ULL, 80) : false;
        auto t2 = std::chrono::steady_clock::now();

        std::cout << "n=" << n << " | Base " << std::setw(3) << b << " (p=" << p << ")"
                  << " | Center=" << (c_ok ? ("YES (ell0=" + std::to_string(ca.sol_C0.size()) + ")") : "NO")
                  << " [" << std::fixed << std::setprecision(1) << std::chrono::duration<double, std::milli>(t1 - t0).count() << " ms]"
                  << " | Outer=" << (o_ok ? ("YES (m=" + std::to_string(oa.sol_P0.size()) + ")") : "NO")
                  << " [" << std::fixed << std::setprecision(1) << std::chrono::duration<double, std::milli>(t2 - t1).count() << " ms]\n";
        if (c_ok && o_ok) {
            std::cout << "  P0 = " << fmt(oa.sol_P0) << "\n"
                      << "  C0 = " << fmt(ca.sol_C0) << "\n"
                      << "  S0 = " << fmt(oa.sol_S0) << "\n";
        }
    }
    return 0;
}
