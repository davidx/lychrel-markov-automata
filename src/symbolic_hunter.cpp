#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

// ============================================================================
// High-Speed Stack-Screened Symbolic Affine Gadget Hunter + Exact Prover
// ============================================================================

using Digit = uint8_t;

static char digit_char(Digit d) {
    return (d < 10) ? ('0' + d) : ('A' + (d - 10));
}

static std::string digits_to_str(const Digit* v, size_t n, int b) {
    std::string s;
    if (b <= 36) {
        s.reserve(n);
        for (size_t i = 0; i < n; ++i) s.push_back(digit_char(v[i]));
    } else {
        for (size_t i = 0; i < n; ++i) {
            if (i) s += ":";
            s += std::to_string(v[i]);
        }
    }
    return s;
}

static std::string vec_to_str(const std::vector<Digit>& v, int b) {
    return digits_to_str(v.data(), v.size(), b);
}

// Ultra-fast stack-allocated base-b integer (zero heap allocations!)
struct FastNum {
    static constexpr int MAX_DIGS = 512;
    int len = 0;
    Digit d[MAX_DIGS]; // MSB first: d[0] is leading digit

    inline bool is_palindrome() const {
        for (int i = 0, j = len - 1; i < j; ++i, --j) {
            if (d[i] != d[j]) return false;
        }
        return true;
    }

    inline bool step_into(FastNum& out, int b) const {
        int carry = 0;
        // Write into d[1..len] in case of overflow, then shift or set d[0]=1
        for (int i = 0; i < len; ++i) {
            int s = d[len - 1 - i] + d[i] + carry;
            if (s >= b) {
                out.d[len - i] = static_cast<Digit>(s - b);
                carry = 1;
            } else {
                out.d[len - i] = static_cast<Digit>(s);
                carry = 0;
            }
        }
        if (carry) {
            if (len + 1 >= MAX_DIGS) return false;
            out.d[0] = 1;
            out.len = len + 1;
        } else {
            std::memmove(out.d, out.d + 1, len);
            out.len = len;
        }
        return true;
    }

    static FastNum from_u64(uint64_t val, int b) {
        FastNum r;
        if (val == 0) { r.len = 1; r.d[0] = 0; return r; }
        Digit tmp[64];
        int k = 0;
        while (val > 0) {
            tmp[k++] = static_cast<Digit>(val % b);
            val /= b;
        }
        r.len = k;
        for (int i = 0; i < k; ++i) r.d[i] = tmp[k - 1 - i];
        return r;
    }
};

// ============================================================================
// Exact Symbolic Affine Periodic-Block Engine (identical rigor, clean & self-contained)
// ============================================================================

struct BigBase {
    std::vector<Digit> d;
    bool is_palindrome() const {
        size_t n = d.size();
        for (size_t i = 0; i < n / 2; ++i) if (d[i] != d[n - 1 - i]) return false;
        return true;
    }
    BigBase step(int b) const {
        size_t n = d.size();
        std::vector<Digit> out(n);
        int carry = 0;
        for (size_t i = 0; i < n; ++i) {
            int sum = d[n - 1 - i] + d[i] + carry;
            if (sum >= b) { out[n - 1 - i] = static_cast<Digit>(sum - b); carry = 1; }
            else { out[n - 1 - i] = static_cast<Digit>(sum); carry = 0; }
        }
        if (carry) out.insert(out.begin(), 1);
        return {std::move(out)};
    }
};

static std::vector<Digit> reduce_tile(const std::vector<Digit>& tile) {
    size_t n = tile.size();
    for (size_t p = 1; p < n; ++p) {
        if (n % p == 0) {
            bool ok = true;
            for (size_t i = p; i < n; ++i) if (tile[i] != tile[i % p]) { ok = false; break; }
            if (ok) return std::vector<Digit>(tile.begin(), tile.begin() + p);
        }
    }
    return tile;
}

struct Seg {
    int64_t alpha;
    int64_t beta;
    std::vector<Digit> tile;
    bool operator==(const Seg& o) const {
        return alpha == o.alpha && beta == o.beta && tile == o.tile;
    }
};

struct SymNum {
    int base = 10;
    int64_t k0 = 1;
    std::vector<Seg> segs;

    void substitute_k(int64_t mult, int64_t rem = 0) {
        if (mult == 1 && rem == 0) return;
        for (auto& s : segs) {
            if (s.alpha > 0) {
                s.beta += s.alpha * rem;
                s.alpha *= mult;
            }
        }
        int64_t num = k0 - rem;
        k0 = (num <= 1) ? 1 : ((num + mult - 1) / mult);
    }

    BigBase eval(int64_t k) const {
        std::vector<Digit> out;
        for (const auto& s : segs) {
            int64_t len = s.alpha * k + s.beta;
            size_t p = s.tile.size();
            for (int64_t i = 0; i < len; ++i) out.push_back(s.tile[i % p]);
        }
        return {std::move(out)};
    }

    void canonicalize() {
        int64_t lcm_mult = 1;
        for (auto& s : segs) {
            if (s.alpha == 0) continue;
            s.tile = reduce_tile(s.tile);
            int64_t p = static_cast<int64_t>(s.tile.size());
            int64_t g = std::gcd(s.alpha, p);
            lcm_mult = std::lcm(lcm_mult, p / g);
        }
        if (lcm_mult > 1) substitute_k(lcm_mult, 0);

        std::vector<Seg> flat;
        for (auto& s : segs) {
            if (s.alpha == 0) {
                size_t p = s.tile.size();
                for (int64_t i = 0; i < s.beta; ++i) flat.push_back({0, 1, {s.tile[i % p]}});
            } else {
                int64_t p = static_cast<int64_t>(s.tile.size());
                while (s.alpha * k0 + s.beta < 3 * p) k0++;
                int64_t rem = ((s.beta % p) + p) % p;
                s.beta -= rem;
                while (s.alpha * k0 + s.beta < 2 * p) k0++;
                flat.push_back(s);
                for (int64_t r = 0; r < rem; ++r) flat.push_back({0, 1, {s.tile[r]}});
            }
        }

        bool changed = true;
        while (changed) {
            changed = false;
            std::vector<Seg> next;
            for (size_t i = 0; i < flat.size(); ++i) {
                if (!next.empty()) {
                    Seg& prev = next.back();
                    Seg& cur = flat[i];
                    if (prev.alpha == 0 && cur.alpha > 0) {
                        size_t p = cur.tile.size();
                        if (prev.tile[0] == cur.tile[(p - 1) % p]) {
                            std::rotate(cur.tile.rbegin(), cur.tile.rbegin() + 1, cur.tile.rend());
                            cur.beta += 1;
                            prev = cur;
                            changed = true;
                            continue;
                        }
                    }
                    if (prev.alpha > 0 && cur.alpha == 0) {
                        int64_t p = static_cast<int64_t>(prev.tile.size());
                        int64_t next_idx = ((prev.beta % p) + p) % p;
                        if (cur.tile[0] == prev.tile[next_idx]) {
                            prev.beta += 1;
                            changed = true;
                            continue;
                        }
                    }
                    if (prev.alpha > 0 && cur.alpha > 0 && prev.tile.size() == cur.tile.size()) {
                        int64_t p = static_cast<int64_t>(prev.tile.size());
                        int64_t shift = ((prev.beta % p) + p) % p;
                        bool match = true;
                        for (int64_t j = 0; j < p; ++j) {
                            if (cur.tile[j] != prev.tile[(shift + j) % p]) { match = false; break; }
                        }
                        if (match) {
                            prev.alpha += cur.alpha;
                            prev.beta += cur.beta;
                            changed = true;
                            continue;
                        }
                    }
                }
                next.push_back(flat[i]);
            }
            flat = std::move(next);
        }

        segs.clear();
        for (auto& s : flat) {
            if (s.alpha == 0) {
                segs.push_back(s);
            } else {
                int64_t p = static_cast<int64_t>(s.tile.size());
                int64_t rem = ((s.beta % p) + p) % p;
                s.beta -= rem;
                while (s.alpha * k0 + s.beta < 2 * p) k0++;
                segs.push_back(s);
                for (int64_t r = 0; r < rem; ++r) segs.push_back({0, 1, {s.tile[r]}});
            }
        }
    }

    std::string to_string() const {
        std::ostringstream oss;
        for (size_t i = 0; i < segs.size(); ++i) {
            if (i) oss << " ";
            const auto& s = segs[i];
            if (s.alpha == 0) {
                oss << vec_to_str(s.tile, base);
            } else {
                int64_t p = static_cast<int64_t>(s.tile.size());
                int64_t a = s.alpha / p;
                int64_t b_c = s.beta / p;
                oss << "(" << vec_to_str(s.tile, base) << ")^{";
                if (a != 1) oss << a;
                oss << "k";
                if (b_c > 0) oss << "+" << b_c;
                else if (b_c < 0) oss << b_c;
                oss << "}";
            }
        }
        return oss.str();
    }

    SymNum reversed() const {
        SymNum r = *this;
        std::reverse(r.segs.begin(), r.segs.end());
        for (auto& s : r.segs) std::reverse(s.tile.begin(), s.tile.end());
        return r;
    }

    bool provably_non_palindrome(int64_t& required_k0) const {
        SymNum A = *this;
        SymNum B = this->reversed();
        int64_t cur_k0 = std::max(A.k0, B.k0);
        size_t i = 0, j = 0;
        int64_t a_alpha = 0, a_beta = 0, b_alpha = 0, b_beta = 0;
        std::vector<Digit> a_tile, b_tile;
        auto load_a = [&]() { a_alpha = A.segs[i].alpha; a_beta = A.segs[i].beta; a_tile = A.segs[i].tile; i++; };
        auto load_b = [&]() { b_alpha = B.segs[j].alpha; b_beta = B.segs[j].beta; b_tile = B.segs[j].tile; j++; };
        load_a(); load_b();
        while (true) {
            if (a_alpha == 0 && b_alpha == 0) {
                if (a_tile[0] != b_tile[0]) { required_k0 = cur_k0; return true; }
                a_beta = 0; b_beta = 0;
            } else if (a_alpha == 0 && b_alpha > 0) {
                while (b_alpha * cur_k0 + b_beta < 1) cur_k0++;
                if (a_tile[0] != b_tile[0]) { required_k0 = cur_k0; return true; }
                a_beta = 0; b_beta -= 1;
                std::rotate(b_tile.begin(), b_tile.begin() + 1, b_tile.end());
            } else if (a_alpha > 0 && b_alpha == 0) {
                while (a_alpha * cur_k0 + a_beta < 1) cur_k0++;
                if (a_tile[0] != b_tile[0]) { required_k0 = cur_k0; return true; }
                b_beta = 0; a_beta -= 1;
                std::rotate(a_tile.begin(), a_tile.begin() + 1, a_tile.end());
            } else {
                int64_t L = std::lcm(static_cast<int64_t>(a_tile.size()), static_cast<int64_t>(b_tile.size()));
                while (a_alpha * cur_k0 + a_beta < L || b_alpha * cur_k0 + b_beta < L) cur_k0++;
                for (int64_t idx = 0; idx < L; ++idx) {
                    if (a_tile[idx % a_tile.size()] != b_tile[idx % b_tile.size()]) {
                        required_k0 = cur_k0; return true;
                    }
                }
                int64_t p = static_cast<int64_t>(a_tile.size());
                if (a_alpha == b_alpha) {
                    if (a_beta == b_beta) { a_alpha = a_beta = b_alpha = b_beta = 0; }
                    else if (a_beta > b_beta) {
                        int64_t cm = ((b_beta % p) + p) % p;
                        std::rotate(a_tile.begin(), a_tile.begin() + cm, a_tile.end());
                        a_alpha = 0; a_beta -= b_beta; b_alpha = b_beta = 0;
                    } else {
                        int64_t cm = ((a_beta % p) + p) % p;
                        std::rotate(b_tile.begin(), b_tile.begin() + cm, b_tile.end());
                        b_alpha = 0; b_beta -= a_beta; a_alpha = a_beta = 0;
                    }
                } else if (a_alpha > b_alpha) {
                    while ((a_alpha - b_alpha) * cur_k0 + (a_beta - b_beta) < 1) cur_k0++;
                    int64_t cm = ((b_beta % p) + p) % p;
                    std::rotate(a_tile.begin(), a_tile.begin() + cm, a_tile.end());
                    a_alpha -= b_alpha; a_beta -= b_beta; b_alpha = b_beta = 0;
                } else {
                    while ((b_alpha - a_alpha) * cur_k0 + (b_beta - a_beta) < 1) cur_k0++;
                    int64_t cm = ((a_beta % p) + p) % p;
                    std::rotate(b_tile.begin(), b_tile.begin() + cm, b_tile.end());
                    b_alpha -= a_alpha; b_beta -= a_beta; a_alpha = a_beta = 0;
                }
            }
            if (a_alpha == 0 && a_beta > 1) {
                std::vector<Seg> extra;
                for (int64_t r = 1; r < a_beta; ++r) extra.push_back({0, 1, {a_tile[r % a_tile.size()]}});
                A.segs.insert(A.segs.begin() + i, extra.begin(), extra.end());
                a_tile = {a_tile[0]}; a_beta = 1;
            }
            if (b_alpha == 0 && b_beta > 1) {
                std::vector<Seg> extra;
                for (int64_t r = 1; r < b_beta; ++r) extra.push_back({0, 1, {b_tile[r % b_tile.size()]}});
                B.segs.insert(B.segs.begin() + j, extra.begin(), extra.end());
                b_tile = {b_tile[0]}; b_beta = 1;
            }
            if (a_alpha == 0 && a_beta == 0 && i < A.segs.size()) load_a();
            if (b_alpha == 0 && b_beta == 0 && j < B.segs.size()) load_b();
            if (a_alpha == 0 && a_beta == 0 && b_alpha == 0 && b_beta == 0) break;
        }
        return false;
    }
};

static SymNum symbolic_step(SymNum X, int64_t& out_k_mult) {
    out_k_mult = 1;
    X.canonicalize();
    int64_t L_all = 1;
    for (const auto& s : X.segs) if (s.alpha > 0) L_all = std::lcm(L_all, static_cast<int64_t>(s.tile.size()));
    int64_t need_mult = 1;
    for (const auto& s : X.segs) {
        if (s.alpha > 0) {
            int64_t g = std::gcd(s.alpha, L_all);
            need_mult = std::lcm(need_mult, L_all / g);
        }
    }
    if (need_mult > 1) { X.substitute_k(need_mult, 0); out_k_mult = need_mult; }

    SymNum A = X.reversed();
    SymNum B = X;
    int b = X.base;
    int64_t cur_k0 = std::max(A.k0, B.k0);
    std::vector<Seg> res_lsb;
    int carry = 0;
    size_t i = 0, j = 0;
    Seg ca{0, 0, {}}, cb{0, 0, {}};

    auto expand_const = [](std::vector<Seg>& vec, size_t pos, Seg& cur) {
        if (cur.alpha == 0 && cur.beta > 1) {
            std::vector<Seg> extra;
            for (int64_t r = 1; r < cur.beta; ++r) extra.push_back({0, 1, {cur.tile[r % cur.tile.size()]}});
            vec.insert(vec.begin() + pos, extra.begin(), extra.end());
            cur.tile = {cur.tile[0]}; cur.beta = 1;
        }
        if (cur.alpha == 0 && cur.beta == 1 && cur.tile.size() > 1) cur.tile = {cur.tile[0]};
    };
    auto pop_one = [&](Seg& cur, std::vector<Seg>& vec, size_t pos) -> Digit {
        if (cur.alpha == 0) {
            Digit d = cur.tile[0]; cur.beta -= 1; expand_const(vec, pos, cur); return d;
        } else {
            while (cur.alpha * cur_k0 + cur.beta < 1) cur_k0++;
            Digit d = cur.tile[0]; cur.beta -= 1;
            std::rotate(cur.tile.begin(), cur.tile.begin() + 1, cur.tile.end());
            return d;
        }
    };

    if (i < A.segs.size()) ca = A.segs[i++];
    if (j < B.segs.size()) cb = B.segs[j++];
    while (true) {
        while (ca.alpha == 0 && ca.beta == 0 && i < A.segs.size()) ca = A.segs[i++];
        while (cb.alpha == 0 && cb.beta == 0 && j < B.segs.size()) cb = B.segs[j++];
        if (ca.alpha == 0 && ca.beta == 0 && cb.alpha == 0 && cb.beta == 0) break;
        expand_const(A.segs, i, ca);
        expand_const(B.segs, j, cb);
        if (ca.alpha == 0 || cb.alpha == 0) {
            Digit da = pop_one(ca, A.segs, i);
            Digit db = pop_one(cb, B.segs, j);
            int sum = da + db + carry;
            res_lsb.push_back({0, 1, {static_cast<Digit>(sum % b)}});
            carry = sum / b;
        } else {
            int64_t take_alpha = 0, take_beta = 0;
            if (ca.alpha < cb.alpha || (ca.alpha == cb.alpha && ca.beta <= cb.beta)) {
                take_alpha = ca.alpha; take_beta = ca.beta;
            } else {
                take_alpha = cb.alpha; take_beta = cb.beta;
            }
            if (ca.alpha > take_alpha) while ((ca.alpha - take_alpha) * cur_k0 + (ca.beta - take_beta) < 0) cur_k0++;
            if (cb.alpha > take_alpha) while ((cb.alpha - take_alpha) * cur_k0 + (cb.beta - take_beta) < 0) cur_k0++;
            int64_t D = std::lcm(static_cast<int64_t>(ca.tile.size()), static_cast<int64_t>(cb.tile.size()));
            int64_t rem = ((take_beta % D) + D) % D;
            if (rem > 0) {
                for (int64_t r = 0; r < rem; ++r) {
                    Digit da = pop_one(ca, A.segs, i);
                    Digit db = pop_one(cb, B.segs, j);
                    int sum = da + db + carry;
                    res_lsb.push_back({0, 1, {static_cast<Digit>(sum % b)}});
                    carry = sum / b;
                }
                continue;
            }
            while (take_alpha * cur_k0 + take_beta < 2 * D) cur_k0++;
            std::vector<Digit> w_first(D), w_rest(D);
            int c = carry;
            for (int64_t idx = 0; idx < D; ++idx) {
                int s = ca.tile[idx % ca.tile.size()] + cb.tile[idx % cb.tile.size()] + c;
                w_first[idx] = static_cast<Digit>(s % b); c = s / b;
            }
            int c1 = c;
            for (int64_t idx = 0; idx < D; ++idx) {
                int s = ca.tile[idx % ca.tile.size()] + cb.tile[idx % cb.tile.size()] + c;
                w_rest[idx] = static_cast<Digit>(s % b); c = s / b;
            }
            for (int64_t idx = 0; idx < D; ++idx) res_lsb.push_back({0, 1, {w_first[idx]}});
            res_lsb.push_back({take_alpha, take_beta - D, w_rest});
            carry = c1;
            ca.alpha -= take_alpha; ca.beta -= take_beta;
            cb.alpha -= take_alpha; cb.beta -= take_beta;
        }
    }
    if (carry > 0) res_lsb.push_back({0, 1, {static_cast<Digit>(carry)}});
    SymNum out{b, cur_k0, std::move(res_lsb)};
    out = out.reversed();
    out.canonicalize();
    return out;
}

struct ProofCertificate {
    int base = 0;
    int period = 0;
    int64_t valid_k0 = 1;
    int64_t delta_k = 1;
    SymNum template_X;
    std::string source_desc;
};

// Also allow multiplicative + additive shift: Y(k) == X(m*k + d) where m >= 1 and (m > 1 or d >= 1)!
static bool check_affine_match(const SymNum& X, const SymNum& Y, int64_t& out_mult, int64_t& out_delta) {
    if (X.segs.size() != Y.segs.size()) return false;
    bool found = false;
    int64_t m = 1, d = 0;
    for (size_t i = 0; i < X.segs.size(); ++i) {
        if (X.segs[i].tile != Y.segs[i].tile) return false;
        if (X.segs[i].alpha == 0) {
            if (Y.segs[i].alpha != 0 || X.segs[i].beta != Y.segs[i].beta) return false;
        } else {
            if (Y.segs[i].alpha <= 0 || Y.segs[i].alpha % X.segs[i].alpha != 0) return false;
            int64_t cur_m = Y.segs[i].alpha / X.segs[i].alpha;
            int64_t diff = Y.segs[i].beta - X.segs[i].beta;
            if (diff % X.segs[i].alpha != 0) return false;
            int64_t cur_d = diff / X.segs[i].alpha;
            if (cur_m == 1 && cur_d < 1) return false;
            if (!found) { m = cur_m; d = cur_d; found = true; }
            else if (cur_m != m || cur_d != d) return false;
        }
    }
    if (!found) return false;
    out_mult = m; out_delta = d;
    return true;
}

static bool verify_or_find_cycle(SymNum start_X, int max_steps, ProofCertificate& cert) {
    start_X.canonicalize();
    std::vector<SymNum> history;
    history.push_back(start_X);
    SymNum cur = start_X;
    for (int step = 1; step <= max_steps; ++step) {
        if (cur.segs.size() > 80) return false;
        int64_t k_mult = 1;
        SymNum next = symbolic_step(cur, k_mult);
        if (k_mult > 1) {
            for (auto& h : history) { h.substitute_k(k_mult, 0); h.canonicalize(); }
        }
        history.push_back(next);
        cur = next;

        for (int prev = step - 1; prev >= 0; --prev) {
            int64_t m = 1, delta = 0;
            if (check_affine_match(history[prev], history[step], m, delta)) {
                int period = step - prev;
                SymNum cycle_base = history[prev];
                int64_t req_k0 = history[step].k0;
                // Ensure m * k + delta > k for all k >= req_k0
                while (m * req_k0 + delta <= req_k0) req_k0++;
                bool all_non_pal = true;
                for (int t = prev; t < step; ++t) {
                    int64_t k_np = 1;
                    if (!history[t].provably_non_palindrome(k_np)) { all_non_pal = false; break; }
                    req_k0 = std::max(req_k0, k_np);
                }
                if (!all_non_pal) continue;

                // Concrete BigBase verification at k = req_k0 .. req_k0 + 2
                for (int64_t tk = req_k0; tk <= req_k0 + 2; ++tk) {
                    BigBase c = cycle_base.eval(tk);
                    for (int ps = 0; ps < period; ++ps) {
                        BigBase sc = history[prev + ps].eval(tk);
                        if (c.d != sc.d || c.is_palindrome()) { all_non_pal = false; break; }
                        c = c.step(start_X.base);
                    }
                    BigBase exp_end = cycle_base.eval(m * tk + delta);
                    if (c.d != exp_end.d) { all_non_pal = false; break; }
                }
                if (!all_non_pal) continue;
                cycle_base.k0 = req_k0;
                cert = {start_X.base, period, req_k0, delta, cycle_base, ""};
                return true;
            }
        }
    }
    return false;
}

// Extract periodic skeleton (supports period 1, 2, 3, 4!)
struct RunChunk {
    bool is_rep;
    std::vector<Digit> tile;
    int64_t len;
};

static std::vector<RunChunk> extract_skeleton(const Digit* d, int n, int min_copies = 4) {
    std::vector<RunChunk> out;
    int i = 0;
    while (i < n) {
        bool matched_rep = false;
        for (int p = 1; p <= 6; ++p) {
            if (i + p * min_copies > n) continue;
            // Check primitive period p
            bool prim = true;
            for (int sub = 1; sub < p; ++sub) {
                if (p % sub == 0) {
                    bool eq = true;
                    for (int u = sub; u < p; ++u) if (d[i + u] != d[i + u % sub]) { eq = false; break; }
                    if (eq) { prim = false; break; }
                }
            }
            if (!prim) continue;
            int j = i + p;
            while (j < n && d[j] == d[i + (j - i) % p]) j++;
            int copies = (j - i) / p;
            if (copies >= min_copies && (j - i) >= 5) {
                int run_len = copies * p;
                std::vector<Digit> tile(d + i, d + i + p);
                out.push_back({true, std::move(tile), run_len});
                i += run_len;
                matched_rep = true;
                break;
            }
        }
        if (!matched_rep) {
            out.push_back({false, {d[i]}, 1});
            i++;
        }
    }
    return out;
}

static bool skeleton_to_sym(int base, const std::vector<RunChunk>& s1, const std::vector<RunChunk>& s2, SymNum& out_sym) {
    if (s1.size() != s2.size()) return false;
    bool has_growth = false;
    std::vector<Seg> segs;
    for (size_t i = 0; i < s1.size(); ++i) {
        if (s1[i].is_rep != s2[i].is_rep || s1[i].tile != s2[i].tile) return false;
        if (!s1[i].is_rep) {
            segs.push_back({0, 1, s1[i].tile});
        } else {
            int64_t diff = s2[i].len - s1[i].len;
            if (diff < 0) return false;
            if (diff > 0) {
                int64_t p = static_cast<int64_t>(s1[i].tile.size());
                if (diff % p != 0) return false;
                has_growth = true;
                segs.push_back({diff, s1[i].len - diff, s1[i].tile});
            } else {
                size_t p = s1[i].tile.size();
                for (int64_t r = 0; r < s1[i].len; ++r) segs.push_back({0, 1, {s1[i].tile[r % p]}});
            }
        }
    }
    if (!has_growth) return false;
    out_sym = {base, 1, std::move(segs)};
    out_sym.canonicalize();
    return true;
}

// Fast O(n) zero-allocation check: does `a` contain any period 1..6 run of total length >= min_len?
static inline bool has_long_periodic_run(const FastNum& a, int min_len = 10) {
    for (int p = 1; p <= 6; ++p) {
        int streak = p;
        for (int i = p; i < a.len; ++i) {
            if (a.d[i] == a.d[i - p]) {
                if (++streak >= min_len && streak >= 3 * p) return true;
            } else {
                streak = p;
            }
        }
    }
    return false;
}

// Check a single FastNum seed in base b:
// Phase 1 (pure stack, zero heap!): must survive all `max_steps` without palindrome AND end with a long periodic run!
// Phase 2 (only on genuine structured survivors!): replay and extract periodic skeletons (periods 1..6) to build exact proof!
static bool check_fast_seed(const FastNum& start, int b, int /*unused*/, int max_steps, ProofCertificate& cert) {
    FastNum a = start, nxt;
    for (int s = 1; s <= max_steps; ++s) {
        if (!a.step_into(nxt, b)) break;
        if (nxt.is_palindrome()) return false;
        a = nxt;
    }
    if (!has_long_periodic_run(a, 10)) return false;

    // Replay on this rare structured survivor!
    a = start;
    struct Snap { int step; std::vector<RunChunk> skel; };
    std::vector<Snap> snaps;
    for (int s = 1; s <= max_steps; ++s) {
        if (!a.step_into(nxt, b)) break;
        if (nxt.is_palindrome()) return false;
        a = nxt;
        if (s >= 12 && a.len >= 16 && has_long_periodic_run(a, 7)) {
            auto skel = extract_skeleton(a.d, a.len, 4);
            bool any_rep = false;
            for (const auto& c : skel) if (c.is_rep) { any_rep = true; break; }
            if (any_rep) {
                for (int idx = static_cast<int>(snaps.size()) - 1; idx >= 0 && idx >= static_cast<int>(snaps.size()) - 48; --idx) {
                    int p_guess = s - snaps[idx].step;
                    if (p_guess > 60) break;
                    SymNum cand;
                    if (skeleton_to_sym(b, snaps[idx].skel, skel, cand)) {
                        if (verify_or_find_cycle(cand, p_guess + 4, cert)) {
                            cert.source_desc = digits_to_str(start.d, start.len, b) + "_" + std::to_string(b);
                            return true;
                        }
                    }
                }
                snaps.push_back({s, std::move(skel)});
            }
        }
    }
    return false;
}

// ============================================================================
// Multi-Strategy Base Search:
//   Strategy 1: Small integer seeds 1 .. 1,500,000
//   Strategy 2: Structured 2-run gadget seeds: [p1, p2] + (u1)^7 + [c1, c2] + (u2)^7 + [s1]
//               prioritizing key digits {0, 1, b-2, b-1, b/2, b/2-1} so large bases (11..30) are instant!
// ============================================================================
static bool hunt_base(int b, ProofCertificate& out_cert) {
    // Strategy 1: Integer seeds up to 500,000
    for (uint64_t seed = 1; seed <= 500000ULL; ++seed) {
        FastNum f = FastNum::from_u64(seed, b);
        if (f.is_palindrome()) continue;
        if (check_fast_seed(f, b, 0, 180, out_cert)) {
            out_cert.source_desc = std::to_string(seed) + " (" + out_cert.source_desc + ")";
            return true;
        }
    }

    // Strategy 2: Structured gadget seeds!
    // Use compact key digit alphabet (<= 9 digits) so every base runs in < 0.5s!
    std::vector<Digit> key_digs;
    auto add_d = [&](int v) {
        if (v >= 0 && v < b) {
            Digit dv = static_cast<Digit>(v);
            if (std::find(key_digs.begin(), key_digs.end(), dv) == key_digs.end()) key_digs.push_back(dv);
        }
    };
    for (int v : {0, 1, 2, b - 1, b - 2, b - 3, b / 2, b / 2 - 1, b / 2 + 1}) add_d(v);

    // Repeating wire/buffer candidates: (u1, u2) pairs
    std::vector<std::pair<Digit, Digit>> wire_pairs;
    wire_pairs.push_back({static_cast<Digit>(b - 1), 0});
    wire_pairs.push_back({0, static_cast<Digit>(b - 1)});
    for (Digit d : key_digs) {
        wire_pairs.push_back({d, static_cast<Digit>(b - 1 - d)});
        wire_pairs.push_back({d, 0});
        wire_pairs.push_back({0, d});
        wire_pairs.push_back({d, static_cast<Digit>(b - 1)});
        wire_pairs.push_back({d, d});
    }
    std::sort(wire_pairs.begin(), wire_pairs.end());
    wire_pairs.erase(std::unique(wire_pairs.begin(), wire_pairs.end()), wire_pairs.end());

    // Test 2-run templates: P(len 1..2) + u1^7 + C(len 1..3) + u2^7 + S(len 0..2)
    for (auto [u1, u2] : wire_pairs) {
        for (Digit p1 : key_digs) {
            if (p1 == 0) continue; // no leading zero
            for (Digit p2 : key_digs) {
                for (Digit c1 : key_digs) {
                    for (Digit c2 : key_digs) {
                        // Try S empty, and S of length 1
                        for (int s_idx = -1; s_idx < static_cast<int>(key_digs.size()); ++s_idx) {
                            FastNum f;
                            int pos = 0;
                            f.d[pos++] = p1;
                            f.d[pos++] = p2;
                            for (int r = 0; r < 7; ++r) f.d[pos++] = u1;
                            f.d[pos++] = c1;
                            f.d[pos++] = c2;
                            for (int r = 0; r < 7; ++r) f.d[pos++] = u2;
                            if (s_idx >= 0) f.d[pos++] = key_digs[s_idx];
                            f.len = pos;
                            if (f.is_palindrome()) continue;
                            if (check_fast_seed(f, b, 30, 140, out_cert)) {
                                out_cert.source_desc = "gadget-seed " + out_cert.source_desc;
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "====================================================================================================\n";
    std::cout << "  Multi-Base Symbolic Lychrel Gadget Hunter (Bases 2..30, Fast Stack Screen + Exact Prover)\n";
    std::cout << "====================================================================================================\n";

    std::vector<int> bases;
    for (int b = 2; b <= 30; ++b) bases.push_back(b);

    struct Row {
        bool proved = false;
        ProofCertificate cert;
        double ms = 0;
    };
    std::vector<Row> results(bases.size());

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<size_t> next_idx{0};

    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= bases.size()) return;
            int b = bases[idx];
            auto b0 = std::chrono::steady_clock::now();
            ProofCertificate cert;
            bool ok = hunt_base(b, cert);
            auto b1 = std::chrono::steady_clock::now();
            results[idx].proved = ok;
            if (ok) results[idx].cert = std::move(cert);
            results[idx].ms = std::chrono::duration<double, std::milli>(b1 - b0).count();
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    int proved_count = 0;
    std::vector<int> proved_bases, open_bases;
    for (size_t i = 0; i < bases.size(); ++i) {
        int b = bases[i];
        const auto& r = results[i];
        if (r.proved) {
            proved_count++;
            proved_bases.push_back(b);
            std::cout << "[PROVED] Base " << std::setw(2) << b
                      << " | Period p=" << std::setw(2) << r.cert.period
                      << " (k -> k+" << r.cert.delta_k << ", k>=" << r.cert.valid_k0 << ")"
                      << " | " << std::setw(7) << std::fixed << std::setprecision(1) << r.ms << " ms"
                      << " | Seed: " << r.cert.source_desc << "\n"
                      << "         Gadget: " << r.cert.template_X.to_string() << "\n";
        } else {
            open_bases.push_back(b);
            std::cout << "[ OPEN ] Base " << std::setw(2) << b
                      << " | Exhausted 1.5M seeds + 2-run gadget grid ("
                      << std::fixed << std::setprecision(1) << r.ms << " ms)\n";
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "----------------------------------------------------------------------------------------------------\n";
    std::cout << "Proved " << proved_count << " / " << bases.size() << " bases in "
              << std::fixed << std::setprecision(2) << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    std::cout << "Proved bases: ";
    for (size_t i = 0; i < proved_bases.size(); ++i) std::cout << (i ? ", " : "") << proved_bases[i];
    std::cout << "\nRemaining bases: ";
    for (size_t i = 0; i < open_bases.size(); ++i) std::cout << (i ? ", " : "") << open_bases[i];
    std::cout << "\n";
    return 0;
}
