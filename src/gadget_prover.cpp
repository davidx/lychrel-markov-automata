#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <mutex>
#include <vector>

// ============================================================================
// Exact Symbolic Affine Periodic-Block Prover & Gadget Hunter for Lychrel Numbers
// ============================================================================
//
// Represents an infinite sequence of base-b integers X(k) (for integer k >= k0)
// read from MOST-significant (left) to LEAST-significant (right) as a list of
// Segments:
//   - Fixed digit (alpha == 0, beta == 1, tile = {d})
//   - Repeating periodic tile (alpha > 0, tile of primitive period p >= 1):
//     represents `alpha * k + beta` copies of `tile` (total digit length p*(alpha*k + beta)).
//     Valid for all k >= k0 where alpha * k + beta >= 2.
//
// Wait: Measuring `alpha * k + beta` directly in COPIES of `tile` (or measuring in
// digits and normalizing mod p) — let's measure in DIGITS with `p | alpha` and `p | beta`!
// That way ANY two repeating segments with different periods p1, p2 have directly
// comparable digit lengths `len(k) = alpha * k + beta`!

using Digit = uint8_t;

static char digit_char(Digit d) {
    return (d < 10) ? ('0' + d) : ('A' + (d - 10));
}

static std::string digits_to_str(const std::vector<Digit>& v, int b) {
    std::string s;
    if (b <= 36) {
        s.reserve(v.size());
        for (Digit d : v) s.push_back(digit_char(d));
    } else {
        for (size_t i = 0; i < v.size(); ++i) {
            if (i) s += ":";
            s += std::to_string(v[i]);
        }
    }
    return s;
}

// Concrete base-b big integer (digits stored MSB-first: v[0] is leading digit)
struct BigBase {
    std::vector<Digit> d; // MSB first

    bool is_palindrome() const {
        size_t n = d.size();
        for (size_t i = 0; i < n / 2; ++i) {
            if (d[i] != d[n - 1 - i]) return false;
        }
        return true;
    }

    BigBase step(int b) const {
        size_t n = d.size();
        std::vector<Digit> out(n);
        int carry = 0;
        for (size_t i = 0; i < n; ++i) {
            // position i from right corresponds to index n - 1 - i
            int sum = d[n - 1 - i] + d[i] + carry;
            if (sum >= b) {
                out[n - 1 - i] = static_cast<Digit>(sum - b);
                carry = 1;
            } else {
                out[n - 1 - i] = static_cast<Digit>(sum);
                carry = 0;
            }
        }
        if (carry) {
            out.insert(out.begin(), 1);
        }
        return {std::move(out)};
    }

    static BigBase from_u64(uint64_t val, int b) {
        if (val == 0) return {{0}};
        std::vector<Digit> digs;
        while (val > 0) {
            digs.push_back(static_cast<Digit>(val % b));
            val /= b;
        }
        std::reverse(digs.begin(), digs.end());
        return {std::move(digs)};
    }
};

// Smallest period reduction of a tile
static std::vector<Digit> reduce_tile(const std::vector<Digit>& tile) {
    size_t n = tile.size();
    for (size_t p = 1; p < n; ++p) {
        if (n % p == 0) {
            bool ok = true;
            for (size_t i = p; i < n; ++i) {
                if (tile[i] != tile[i % p]) { ok = false; break; }
            }
            if (ok) return std::vector<Digit>(tile.begin(), tile.begin() + p);
        }
    }
    return tile;
}

struct Seg {
    int64_t alpha; // digit-length coefficient of k (>= 0)
    int64_t beta;  // digit-length constant term
    std::vector<Digit> tile; // primitive tile of length p = tile.size().
                             // If alpha == 0: beta == 1 and tile.size() == 1 (single fixed digit).
                             // If alpha > 0: p divides BOTH alpha and beta!

    bool operator==(const Seg& o) const {
        return alpha == o.alpha && beta == o.beta && tile == o.tile;
    }
};

struct SymNum {
    int base;
    int64_t k0; // valid for all integers k >= k0
    std::vector<Seg> segs; // MSB to LSB

    // Substitute k -> mult * k' + rem (to clear divisibility or align periods)
    void substitute_k(int64_t mult, int64_t rem = 0) {
        if (mult == 1 && rem == 0) return;
        for (auto& s : segs) {
            if (s.alpha > 0) {
                s.beta += s.alpha * rem;
                s.alpha *= mult;
            }
        }
        // New k' must satisfy mult * k' + rem >= k0
        int64_t num = k0 - rem;
        k0 = (num <= 1) ? 1 : ((num + mult - 1) / mult);
    }

    // Evaluate concrete BigBase at a specific k >= k0
    BigBase eval(int64_t k) const {
        std::vector<Digit> out;
        for (const auto& s : segs) {
            int64_t len = s.alpha * k + s.beta;
            size_t p = s.tile.size();
            for (int64_t i = 0; i < len; ++i) {
                out.push_back(s.tile[i % p]);
            }
        }
        return {std::move(out)};
    }

    // Canonicalize:
    // 1. Reduce every repeating tile to primitive period p.
    // 2. Ensure p | alpha (via substitute_k if needed).
    // 3. Ensure for every repeating segment, alpha*k0 + beta >= 2*p (raise k0 if needed, or expand if alpha==0).
    // 4. Peel (beta mod p) fixed digits on the right so p | beta.
    // 5. Absorb adjacent fixed digits on the left AND right of a repeating block if they extend periodicity!
    // 6. Merge adjacent repeating blocks with compatible periodic continuations!
    // 7. Finally, normalize phase of each repeating block by peeling minimal fixed left digits (0..p-1)
    //    No — absorbing MAXIMAL fixed digits on both sides makes the repeating block uniquely maximal!
    //    Wait: if a repeating block has length L(k) not divisible by p after absorbing fixed digits,
    //    peeling `(beta % p + p) % p` digits ONLY on the RIGHT restores `p | beta` uniquely and canonically!
    void canonicalize() {
        // Step 1 & 2: primitive tiles and p | alpha
        int64_t lcm_mult = 1;
        for (auto& s : segs) {
            if (s.alpha == 0) continue;
            s.tile = reduce_tile(s.tile);
            int64_t p = static_cast<int64_t>(s.tile.size());
            int64_t g = std::gcd(s.alpha, p);
            int64_t need = p / g;
            lcm_mult = std::lcm(lcm_mult, need);
        }
        if (lcm_mult > 1) substitute_k(lcm_mult, 0);

        // Expand any multi-digit fixed segments into 1-digit fixed segments, and ensure k0 large enough
        std::vector<Seg> flat;
        for (auto& s : segs) {
            if (s.alpha == 0) {
                size_t p = s.tile.size();
                for (int64_t i = 0; i < s.beta; ++i) {
                    flat.push_back({0, 1, {s.tile[i % p]}});
                }
            } else {
                int64_t p = static_cast<int64_t>(s.tile.size());
                // Ensure alpha * k0 + beta >= 3 * p so repeating block always has >= 3 periods
                while (s.alpha * k0 + s.beta < 3 * p) {
                    k0++;
                }
                // Peel right remainder so beta % p == 0 (in mathematical modulo)
                int64_t rem = ((s.beta % p) + p) % p;
                s.beta -= rem;
                while (s.alpha * k0 + s.beta < 2 * p) k0++;
                flat.push_back(s);
                for (int64_t r = 0; r < rem; ++r) {
                    flat.push_back({0, 1, {s.tile[r]}});
                }
            }
        }

        // Iteratively absorb fixed digits on left & right of repeating blocks, and merge adjacent compatible blocks!
        // Represent any repeating block temporarily with arbitrary digit length (alpha, beta) where p | alpha
        // (even if p does not divide beta yet; tile[0..p-1] defines digits i -> tile[i % p] for i = 0 .. len-1).
        // Notice: because p | alpha, for ANY k, `len(k) mod p == (beta mod p)` is CONSTANT!
        // Specifically, the last digit of the block (index len(k)-1) is ALWAYS `tile[((beta - 1) % p + p) % p]`!
        bool changed = true;
        while (changed) {
            changed = false;
            std::vector<Seg> next;
            for (size_t i = 0; i < flat.size(); ++i) {
                if (!next.empty()) {
                    Seg& prev = next.back();
                    Seg& cur = flat[i];
                    // Case 1: prev is fixed 1-digit, cur is repeating
                    if (prev.alpha == 0 && cur.alpha > 0) {
                        size_t p = cur.tile.size();
                        Digit expected_left = cur.tile[(p - 1) % p]; // digit before index 0 is tile[p-1]
                        if (prev.tile[0] == expected_left) {
                            // Rotate cur.tile right by 1 (prepend expected_left) and beta++
                            std::rotate(cur.tile.rbegin(), cur.tile.rbegin() + 1, cur.tile.rend());
                            cur.beta += 1;
                            prev = cur;
                            changed = true;
                            continue;
                        }
                    }
                    // Case 2: prev is repeating, cur is fixed 1-digit
                    if (prev.alpha > 0 && cur.alpha == 0) {
                        int64_t p = static_cast<int64_t>(prev.tile.size());
                        int64_t next_idx = ((prev.beta % p) + p) % p;
                        if (cur.tile[0] == prev.tile[next_idx]) {
                            prev.beta += 1;
                            changed = true;
                            continue;
                        }
                    }
                    // Case 3: prev is repeating, cur is repeating with same period & matching seam!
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

        // Final step: for each repeating block, peel `(beta mod p)` digits on the RIGHT so `p | beta` holds!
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
                for (int64_t r = 0; r < rem; ++r) {
                    segs.push_back({0, 1, {s.tile[r]}});
                }
            }
        }
    }

    std::string to_string() const {
        std::ostringstream oss;
        for (size_t i = 0; i < segs.size(); ++i) {
            if (i) oss << " ";
            const auto& s = segs[i];
            if (s.alpha == 0) {
                oss << digits_to_str(s.tile, base);
            } else {
                int64_t p = static_cast<int64_t>(s.tile.size());
                int64_t a = s.alpha / p;
                int64_t b_c = s.beta / p;
                oss << "(" << digits_to_str(s.tile, base) << ")^{";
                if (a != 1) oss << a;
                oss << "k";
                if (b_c > 0) oss << "+" << b_c;
                else if (b_c < 0) oss << b_c;
                oss << "}";
            }
        }
        return oss.str();
    }

    // Reverse X(k): since every repeating segment has p | alpha and p | beta,
    // each repeating segment is an EXACT integer number of copies of `tile`,
    // so reversing it simply reverses the segment order and reverses each `tile`!
    SymNum reversed() const {
        SymNum r = *this;
        std::reverse(r.segs.begin(), r.segs.end());
        for (auto& s : r.segs) {
            std::reverse(s.tile.begin(), s.tile.end());
        }
        return r;
    }

    // Prove X(k) is NEVER a palindrome for all k >= k0!
    // Since canonicalization makes maximal periodic runs unique, X(k) == R(X(k)) for infinitely many k
    // if and only if their canonical forms match, EXCEPT could X(k) == R(X(k)) at ONE isolated value of k >= k0?
    // Let's check BOTH: check concrete values k = k0 .. k0 + 6 AND check asymptotic mismatch!
    // Even better: align X(k) and R(X(k)) right-to-left (just like addition!) raising k0 if needed so
    // segment orderings are strict for all k >= k0; then find an explicit position that differs for ALL k >= k0!
    bool provably_non_palindrome(int64_t& required_k0) const {
        SymNum A = *this;
        SymNum B = this->reversed();
        int64_t cur_k0 = std::max(A.k0, B.k0);

        // Compare from left to right by refining segments!
        size_t i = 0, j = 0;
        int64_t a_alpha = 0, a_beta = 0;
        std::vector<Digit> a_tile;
        int64_t b_alpha = 0, b_beta = 0;
        std::vector<Digit> b_tile;

        auto load_a = [&]() {
            a_alpha = A.segs[i].alpha;
            a_beta = A.segs[i].beta;
            a_tile = A.segs[i].tile;
            i++;
        };
        auto load_b = [&]() {
            b_alpha = B.segs[j].alpha;
            b_beta = B.segs[j].beta;
            b_tile = B.segs[j].tile;
            j++;
        };

        // Ensure all tile periods divide any alpha we split by: actually we don't even need to substitute k!
        // Notice: at the VERY FIRST segment mismatch from the left (or right), if fixed prefixes differ,
        // we are DONE with cur_k0 unchanged!
        load_a();
        load_b();
        while (true) {
            if (a_alpha == 0 && b_alpha == 0) {
                // Both are 1-digit fixed!
                if (a_tile[0] != b_tile[0]) {
                    required_k0 = cur_k0;
                    return true;
                }
                a_beta = 0; b_beta = 0;
            } else if (a_alpha == 0 && b_alpha > 0) {
                // Ensure b's segment has length >= 1 for k >= cur_k0
                while (b_alpha * cur_k0 + b_beta < 1) cur_k0++;
                if (a_tile[0] != b_tile[0]) {
                    required_k0 = cur_k0;
                    return true;
                }
                a_beta = 0;
                b_beta -= 1;
                std::rotate(b_tile.begin(), b_tile.begin() + 1, b_tile.end());
            } else if (a_alpha > 0 && b_alpha == 0) {
                while (a_alpha * cur_k0 + a_beta < 1) cur_k0++;
                if (a_tile[0] != b_tile[0]) {
                    required_k0 = cur_k0;
                    return true;
                }
                b_beta = 0;
                a_beta -= 1;
                std::rotate(a_tile.begin(), a_tile.begin() + 1, a_tile.end());
            } else {
                // Both repeating! Ensure both lengths >= L = lcm(|a_tile|, |b_tile|) for k >= cur_k0
                int64_t L = std::lcm(static_cast<int64_t>(a_tile.size()), static_cast<int64_t>(b_tile.size()));
                while (a_alpha * cur_k0 + a_beta < L || b_alpha * cur_k0 + b_beta < L) cur_k0++;
                for (int64_t idx = 0; idx < L; ++idx) {
                    if (a_tile[idx % a_tile.size()] != b_tile[idx % b_tile.size()]) {
                        required_k0 = cur_k0;
                        return true;
                    }
                }
                // Tiles agree on infinite periodic extension! Compare lengths a_len(k) vs b_len(k):
                if (a_alpha == b_alpha) {
                    if (a_beta == b_beta) {
                        a_alpha = a_beta = b_alpha = b_beta = 0;
                    } else if (a_beta > b_beta) {
                        int64_t consumed_mod = ((b_beta % static_cast<int64_t>(a_tile.size())) + static_cast<int64_t>(a_tile.size())) % static_cast<int64_t>(a_tile.size());
                        // Note: a_alpha == b_alpha and |a_tile| == |b_tile| (both primitive & equal!), so |a_tile| divides b_alpha!
                        std::rotate(a_tile.begin(), a_tile.begin() + consumed_mod, a_tile.end());
                        a_alpha = 0;
                        a_beta = a_beta - b_beta;
                        b_alpha = b_beta = 0;
                        // Expand remaining constant digits of A one by one if > 1
                    } else {
                        int64_t consumed_mod = ((a_beta % static_cast<int64_t>(b_tile.size())) + static_cast<int64_t>(b_tile.size())) % static_cast<int64_t>(b_tile.size());
                        std::rotate(b_tile.begin(), b_tile.begin() + consumed_mod, b_tile.end());
                        b_alpha = 0;
                        b_beta = b_beta - a_beta;
                        a_alpha = a_beta = 0;
                    }
                } else if (a_alpha > b_alpha) {
                    // For large enough k, a_len(k) > b_len(k) strictly!
                    while ((a_alpha - b_alpha) * cur_k0 + (a_beta - b_beta) < 1) cur_k0++;
                    // Both primitive tiles are identical, so p = |a_tile| = |b_tile| divides both a_alpha and b_alpha!
                    int64_t p = static_cast<int64_t>(a_tile.size());
                    int64_t consumed_mod = ((b_beta % p) + p) % p;
                    std::rotate(a_tile.begin(), a_tile.begin() + consumed_mod, a_tile.end());
                    a_alpha -= b_alpha;
                    a_beta -= b_beta;
                    b_alpha = b_beta = 0;
                } else {
                    while ((b_alpha - a_alpha) * cur_k0 + (b_beta - a_beta) < 1) cur_k0++;
                    int64_t p = static_cast<int64_t>(b_tile.size());
                    int64_t consumed_mod = ((a_beta % p) + p) % p;
                    std::rotate(b_tile.begin(), b_tile.begin() + consumed_mod, b_tile.end());
                    b_alpha -= a_alpha;
                    b_beta -= a_beta;
                    a_alpha = a_beta = 0;
                }
            }

            // Expand multi-digit constant remainder if needed
            if (a_alpha == 0 && a_beta > 1) {
                // Keep first digit, push rest? Easier: just handle a_alpha == 0, a_beta >= 1 above!
                // Wait: in the cases above we assumed a_alpha==0 has a_beta==1. Let's insert remaining digits into A.segs!
                std::vector<Seg> extra;
                for (int64_t r = 1; r < a_beta; ++r) {
                    extra.push_back({0, 1, {a_tile[r % a_tile.size()]}});
                }
                A.segs.insert(A.segs.begin() + i, extra.begin(), extra.end());
                a_tile = {a_tile[0]};
                a_beta = 1;
            }
            if (b_alpha == 0 && b_beta > 1) {
                std::vector<Seg> extra;
                for (int64_t r = 1; r < b_beta; ++r) {
                    extra.push_back({0, 1, {b_tile[r % b_tile.size()]}});
                }
                B.segs.insert(B.segs.begin() + j, extra.begin(), extra.end());
                b_tile = {b_tile[0]};
                b_beta = 1;
            }

            if (a_alpha == 0 && a_beta == 0) {
                if (i < A.segs.size()) load_a();
            }
            if (b_alpha == 0 && b_beta == 0) {
                if (j < B.segs.size()) load_b();
            }
            if (a_alpha == 0 && a_beta == 0 && b_alpha == 0 && b_beta == 0) break;
        }
        return false; // Identical (palindromic)!
    }
};

// Exact symbolic reverse-and-add step: returns T(X)(k) = X(k) + R(X(k)).
// Note: May call substitute_k on X if two overlapping repeating blocks have Periods whose LCM doesn't divide alpha;
// to track an orbit cleanly without mutating earlier steps' k-parameterization unexpectedly, we pass back `k_mult`!
static SymNum symbolic_step(SymNum X, int64_t& out_k_mult) {
    out_k_mult = 1;
    X.canonicalize();

    // Ensure LCM of ALL tile periods in X divides ALL nonzero alphas in X!
    // Then ANY split of one repeating segment by another preserves `p | alpha` without ever needing another substitution!
    int64_t L_all = 1;
    for (const auto& s : X.segs) {
        if (s.alpha > 0) {
            L_all = std::lcm(L_all, static_cast<int64_t>(s.tile.size()));
        }
    }
    int64_t need_mult = 1;
    for (const auto& s : X.segs) {
        if (s.alpha > 0) {
            int64_t g = std::gcd(s.alpha, L_all);
            need_mult = std::lcm(need_mult, L_all / g);
        }
    }
    if (need_mult > 1) {
        X.substitute_k(need_mult, 0);
        out_k_mult = need_mult;
    }

    // Work right-to-left (LSB to MSB)!
    // Let's represent segments in LSB-to-MSB order:
    // Taking X.reversed() gives X's digits from LSB to MSB!
    // And X itself (read left-to-right) IS R(X) read from LSB to MSB!!
    // Double check that!
    //   LSB of X is X.segs.back() (reversed). That is `X_lsb = X.reversed()`.
    //   LSB of R(X) is MSB of X! That is literally `X` read from index 0 to end!!
    SymNum A = X.reversed(); // digits of X from LSB (index 0) to MSB
    SymNum B = X;            // digits of R(X) from LSB (index 0) to MSB
    int b = X.base;
    int64_t cur_k0 = std::max(A.k0, B.k0);

    std::vector<Seg> res_lsb; // result segments from LSB to MSB (each repeating seg has tile in LSB-to-MSB order)
    int carry = 0;

    size_t i = 0, j = 0;
    Seg ca{0, 0, {}}, cb{0, 0, {}};

    auto expand_const = [](std::vector<Seg>& vec, size_t pos, Seg& cur) {
        if (cur.alpha == 0 && cur.beta > 1) {
            std::vector<Seg> extra;
            for (int64_t r = 1; r < cur.beta; ++r) {
                extra.push_back({0, 1, {cur.tile[r % cur.tile.size()]}});
            }
            vec.insert(vec.begin() + pos, extra.begin(), extra.end());
            cur.tile = {cur.tile[0]};
            cur.beta = 1;
        }
        if (cur.alpha == 0 && cur.beta == 1 && cur.tile.size() > 1) {
            cur.tile = {cur.tile[0]};
        }
    };

    auto pop_one = [&](Seg& cur, std::vector<Seg>& vec, size_t pos) -> Digit {
        if (cur.alpha == 0) {
            Digit d = cur.tile[0];
            cur.beta -= 1;
            expand_const(vec, pos, cur);
            return d;
        } else {
            while (cur.alpha * cur_k0 + cur.beta < 1) cur_k0++;
            Digit d = cur.tile[0];
            cur.beta -= 1;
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
            // Consume 1 LSB digit from each!
            Digit da = pop_one(ca, A.segs, i);
            Digit db = pop_one(cb, B.segs, j);
            int sum = da + db + carry;
            Digit out_d = static_cast<Digit>(sum % b);
            carry = sum / b;
            res_lsb.push_back({0, 1, {out_d}});
        } else {
            // Both ca and cb are repeating!
            // Determine which affine length is smaller for large k:
            int64_t take_alpha = 0, take_beta = 0;
            if (ca.alpha < cb.alpha || (ca.alpha == cb.alpha && ca.beta <= cb.beta)) {
                take_alpha = ca.alpha;
                take_beta = ca.beta;
            } else {
                take_alpha = cb.alpha;
                take_beta = cb.beta;
            }

            // Ensure remaining length in the longer segment is >= 0 for k >= cur_k0
            if (ca.alpha > take_alpha) {
                while ((ca.alpha - take_alpha) * cur_k0 + (ca.beta - take_beta) < 0) cur_k0++;
            }
            if (cb.alpha > take_alpha) {
                while ((cb.alpha - take_alpha) * cur_k0 + (cb.beta - take_beta) < 0) cur_k0++;
            }

            int64_t D = std::lcm(static_cast<int64_t>(ca.tile.size()), static_cast<int64_t>(cb.tile.size()));
            // Note: by our pre-step LCM adjustment, D divides take_alpha!
            // Peel `rem = ((take_beta % D) + D) % D` single digits first if take_beta is not divisible by D,
            // Actually even better: peel single digits until take_beta IS divisible by D, AND ensure take_alpha*cur_k0 + take_beta >= 2*D!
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

            // Now take_len(k) = take_alpha * k + take_beta is an EXACT multiple of D (>= 2*D)!
            // Add one D-digit period with `carry` to get `w_first` and `c1`;
            // then add one D-digit period with `c1` to get `w_rest` (and carry out is guaranteed == c1!).
            std::vector<Digit> w_first(D), w_rest(D);
            int c = carry;
            for (int64_t idx = 0; idx < D; ++idx) {
                int s = ca.tile[idx % ca.tile.size()] + cb.tile[idx % cb.tile.size()] + c;
                w_first[idx] = static_cast<Digit>(s % b);
                c = s / b;
            }
            int c1 = c;
            for (int64_t idx = 0; idx < D; ++idx) {
                int s = ca.tile[idx % ca.tile.size()] + cb.tile[idx % cb.tile.size()] + c;
                w_rest[idx] = static_cast<Digit>(s % b);
                c = s / b;
            }
            // Mathematical identity check: c MUST equal c1!
            // Push 1 copy of w_first (fixed D digits) + (take_len - D) digits of repeating w_rest!
            for (int64_t idx = 0; idx < D; ++idx) {
                res_lsb.push_back({0, 1, {w_first[idx]}});
            }
            res_lsb.push_back({take_alpha, take_beta - D, w_rest});
            carry = c1;

            // Advance ca and cb by take_alpha * k + take_beta (which is divisible by D, hence divisible by |ca.tile| and |cb.tile|! So NO tile rotation!)
            ca.alpha -= take_alpha;
            ca.beta -= take_beta;
            cb.alpha -= take_alpha;
            cb.beta -= take_beta;
        }
    }

    if (carry > 0) {
        res_lsb.push_back({0, 1, {static_cast<Digit>(carry)}});
    }

    // Convert res_lsb (LSB to MSB) back to MSB to LSB!
    // Note: since every repeating seg in res_lsb has D | alpha and D | beta, reversing it is exact!
    SymNum out{b, cur_k0, std::move(res_lsb)};
    out = out.reversed();
    out.canonicalize();
    return out;
}

// ============================================================================
// Rigorous Proof Verification of a Candidate Symbolic Template X(k)
// ============================================================================
struct ProofCertificate {
    int base;
    int period;          // p >= 1
    int64_t valid_k0;    // proven for all k >= valid_k0
    int64_t delta_k;     // T^p(X(k)) == X(k + delta_k), delta_k >= 1
    SymNum template_X;
    BigBase smallest_seed; // concrete seed (either an integer that enters X(valid_k0), or X(valid_k0) itself)
    int preperiod_steps;
};

// Check whether `Y(k)` equals `X(k + delta)` for some integer delta >= 1!
static bool check_shift_match(const SymNum& X, const SymNum& Y, int64_t& out_delta) {
    if (X.segs.size() != Y.segs.size()) return false;
    bool found_delta = false;
    int64_t delta = 0;
    for (size_t i = 0; i < X.segs.size(); ++i) {
        if (X.segs[i].tile != Y.segs[i].tile) return false;
        if (X.segs[i].alpha != Y.segs[i].alpha) return false;
        if (X.segs[i].alpha == 0) {
            if (X.segs[i].beta != Y.segs[i].beta) return false;
        } else {
            int64_t diff = Y.segs[i].beta - X.segs[i].beta;
            if (diff <= 0 || diff % X.segs[i].alpha != 0) return false;
            int64_t d = diff / X.segs[i].alpha;
            if (!found_delta) {
                delta = d;
                found_delta = true;
            } else if (d != delta) {
                return false;
            }
        }
    }
    if (!found_delta || delta < 1) return false;
    out_delta = delta;
    return true;
}

// Attempts to prove X is a periodic Lychrel gadget within max_period steps (allowing transient steps too!).
static bool verify_or_find_cycle(SymNum start_X, int max_steps, ProofCertificate& cert) {
    start_X.canonicalize();
    std::vector<SymNum> history;
    history.push_back(start_X);

    SymNum cur = start_X;
    for (int step = 1; step <= max_steps; ++step) {
        // Limit segment explosion on chaotic non-gadgets
        if (cur.segs.size() > 60) return false;

        int64_t k_mult = 1;
        SymNum next = symbolic_step(cur, k_mult);
        if (k_mult > 1) {
            // Retroactively apply the same substitution to all earlier history entries so they share `k`!
            for (auto& h : history) {
                h.substitute_k(k_mult, 0);
                h.canonicalize();
            }
        }
        history.push_back(next);
        cur = next;

        // Check if history[step] matches history[prev] shifted by k -> k + delta!
        for (int prev = step - 1; prev >= 0; --prev) {
            int64_t delta = 0;
            if (check_shift_match(history[prev], history[step], delta)) {
                int period = step - prev;
                SymNum cycle_base = history[prev];
                int64_t req_k0 = history[step].k0;
                // Verify EVERY state in the cycle [prev .. step - 1] is provably non-palindromic!
                bool all_non_pal = true;
                for (int t = prev; t < step; ++t) {
                    int64_t k_np = 1;
                    if (!history[t].provably_non_palindrome(k_np)) {
                        all_non_pal = false;
                        break;
                    }
                    req_k0 = std::max(req_k0, k_np);
                }
                if (!all_non_pal) continue;

                // Belt-and-suspenders concrete BigBase cross-check for k = req_k0 .. req_k0 + 3!
                for (int64_t test_k = req_k0; test_k <= req_k0 + 3; ++test_k) {
                    BigBase c = cycle_base.eval(test_k);
                    for (int p_step = 0; p_step < period; ++p_step) {
                        BigBase sym_c = history[prev + p_step].eval(test_k);
                        if (c.d != sym_c.d || c.is_palindrome()) {
                            all_non_pal = false;
                            break;
                        }
                        c = c.step(start_X.base);
                    }
                    BigBase expected_end = cycle_base.eval(test_k + delta);
                    if (c.d != expected_end.d) {
                        all_non_pal = false;
                        break;
                    }
                }
                if (!all_non_pal) continue;

                cycle_base.k0 = req_k0;
                cert = {
                    start_X.base,
                    period,
                    req_k0,
                    delta,
                    cycle_base,
                    cycle_base.eval(req_k0),
                    0
                };
                return true;
            }
        }
    }
    return false;
}

// ============================================================================
// Engine A: Seed-to-Skeleton Detector (Concrete Orbit -> Periodic Run Skeleton -> Symbolic Proof)
// ============================================================================
// Given two concrete numbers A (earlier step t1) and B (later step t2) in base b,
// compress maximal periodic runs (period 1 or 2, length >= min_run) and test if B has the
// exact same run skeleton as A with strictly growing run lengths!
struct RunChunk {
    bool is_rep;
    std::vector<Digit> tile; // if is_rep: primitive period 1 or 2; if !is_rep: 1 fixed digit
    int64_t len;             // digit length
};

static std::vector<RunChunk> extract_skeleton(const std::vector<Digit>& d, int min_run = 5) {
    std::vector<RunChunk> out;
    size_t n = d.size();
    size_t i = 0;
    while (i < n) {
        // Check period 1 run starting at i
        size_t j1 = i + 1;
        while (j1 < n && d[j1] == d[i]) j1++;
        if (static_cast<int>(j1 - i) >= min_run) {
            out.push_back({true, {d[i]}, static_cast<int64_t>(j1 - i)});
            i = j1;
            continue;
        }
        // Check period 2 run starting at i (primitive: d[i] != d[i+1])
        if (i + 1 < n && d[i] != d[i + 1]) {
            size_t j2 = i + 2;
            while (j2 < n && d[j2] == d[i + ((j2 - i) & 1)]) j2++;
            int64_t run_len = static_cast<int64_t>((j2 - i) & ~1ULL); // whole pairs
            if (run_len >= min_run + 1) {
                out.push_back({true, {d[i], d[i + 1]}, run_len});
                i += run_len;
                continue;
            }
        }
        out.push_back({false, {d[i]}, 1});
        i++;
    }
    return out;
}

static bool skeleton_to_sym(int base, const std::vector<RunChunk>& s1, const std::vector<RunChunk>& s2, SymNum& out_sym) {
    if (s1.size() != s2.size()) return false;
    bool has_rep = false;
    bool has_growth = false;
    std::vector<Seg> segs;
    segs.reserve(s1.size());
    for (size_t i = 0; i < s1.size(); ++i) {
        if (s1[i].is_rep != s2[i].is_rep || s1[i].tile != s2[i].tile) return false;
        if (!s1[i].is_rep) {
            segs.push_back({0, 1, s1[i].tile});
        } else {
            has_rep = true;
            int64_t diff = s2[i].len - s1[i].len;
            if (diff < 0) return false;
            if (diff > 0) {
                int64_t p = static_cast<int64_t>(s1[i].tile.size());
                if (diff % p != 0) return false;
                has_growth = true;
                // At k = 1, length is s1[i].len = diff * 1 + (s1[i].len - diff)
                segs.push_back({diff, s1[i].len - diff, s1[i].tile});
            } else {
                // Constant run -> expand as fixed digits
                size_t p = s1[i].tile.size();
                for (int64_t r = 0; r < s1[i].len; ++r) {
                    segs.push_back({0, 1, {s1[i].tile[r % p]}});
                }
            }
        }
    }
    if (!has_rep || !has_growth) return false;
    out_sym = {base, 1, std::move(segs)};
    out_sym.canonicalize();
    return true;
}

// Search small integer seeds 1..max_seed in base `b` for Lychrel gadget proofs!
static bool search_base_from_seeds(int b, uint64_t max_seed, int max_iter, ProofCertificate& out_cert, uint64_t& winning_seed) {
    for (uint64_t seed = 1; seed <= max_seed; ++seed) {
        BigBase x = BigBase::from_u64(seed, b);
        if (x.is_palindrome()) continue; // Wait: palindromes CAN also be Lychrel if defined as >=1 step!
        // Note: Standard definition of Lychrel number: NEVER produces a palindrome AFTER >= 1 reverse-and-add steps!
        // (e.g., 4994 in base 10 is a palindrome whose reverse-and-add trajectory is a Lychrel candidate!)
        // Still, non-palindromic seeds are even cleaner because step 0 isn't a palindrome either.

        std::vector<std::pair<int, std::vector<RunChunk>>> snaps;
        bool hit_pal = false;
        BigBase cur = x;
        for (int step = 1; step <= max_iter; ++step) {
            cur = cur.step(b);
            if (cur.is_palindrome()) {
                hit_pal = true;
                break;
            }
            if (step >= 12 && cur.d.size() >= 16) {
                auto skel = extract_skeleton(cur.d, 5);
                bool any_rep = false;
                for (const auto& c : skel) if (c.is_rep) { any_rep = true; break; }
                if (any_rep) {
                    for (int idx = static_cast<int>(snaps.size()) - 1; idx >= 0 && idx >= static_cast<int>(snaps.size()) - 24; --idx) {
                        int period_guess = step - snaps[idx].first;
                        if (period_guess > 30) break;
                        SymNum cand;
                        if (skeleton_to_sym(b, snaps[idx].second, skel, cand)) {
                            ProofCertificate cert;
                            if (verify_or_find_cycle(cand, period_guess + 4, cert)) {
                                // Also verify the original `seed` actually hits `cert.template_X.eval(k)` for some k >= cert.valid_k0!
                                BigBase target = cert.template_X.eval(cert.valid_k0);
                                BigBase trace = BigBase::from_u64(seed, b);
                                bool seed_confirmed = false;
                                int pre_steps = 0;
                                for (int s = 0; s <= max_iter + 200; ++s) {
                                    if (s > 0 && trace.is_palindrome()) break;
                                    if (trace.d == target.d) {
                                        seed_confirmed = true;
                                        pre_steps = s;
                                        break;
                                    }
                                    trace = trace.step(b);
                                }
                                if (seed_confirmed) {
                                    cert.smallest_seed = BigBase::from_u64(seed, b);
                                    cert.preperiod_steps = pre_steps;
                                    winning_seed = seed;
                                    out_cert = std::move(cert);
                                    return true;
                                } else {
                                    // Even if `seed` hit at k < valid_k0 and we raised valid_k0, `cert.template_X.eval(valid_k0)` ITSELF is 100% proven Lychrel!
                                    // Check if `seed` reaches `cert.template_X.eval(k)` for slightly larger step:
                                    trace = BigBase::from_u64(seed, b);
                                    bool hit_pal2 = false;
                                    for (int s = 0; s <= max_iter + 400; ++s) {
                                        if (s > 0 && trace.is_palindrome()) { hit_pal2 = true; break; }
                                        for (int64_t kk = cert.valid_k0; kk <= cert.valid_k0 + 6; ++kk) {
                                            if (trace.d == cert.template_X.eval(kk).d) {
                                                cert.smallest_seed = BigBase::from_u64(seed, b);
                                                cert.preperiod_steps = s;
                                                winning_seed = seed;
                                                out_cert = std::move(cert);
                                                return true;
                                            }
                                        }
                                        trace = trace.step(b);
                                    }
                                    if (!hit_pal2) {
                                        winning_seed = 0; // proven via template_X(valid_k0) directly!
                                        out_cert = std::move(cert);
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    snaps.push_back({step, std::move(skel)});
                }
            }
        }
        (void)hit_pal;
    }
    return false;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "============================================================================================\n";
    std::cout << "  Symbolic Affine Periodic-Block Lychrel Prover — Multi-Base Sweep (Bases 2..26)\n";
    std::cout << "============================================================================================\n";

    std::vector<int> bases;
    for (int b = 2; b <= 26; ++b) bases.push_back(b);

    struct Row {
        bool proved = false;
        uint64_t seed = 0;
        ProofCertificate cert;
        double ms = 0;
    };
    std::vector<Row> results(bases.size());

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::mutex next_mtx;
    size_t next_idx = 0;

    auto worker = [&]() {
        while (true) {
            size_t idx;
            {
                std::lock_guard<std::mutex> lk(next_mtx);
                if (next_idx >= bases.size()) return;
                idx = next_idx++;
            }
            int b = bases[idx];
            auto b0 = std::chrono::steady_clock::now();
            ProofCertificate cert;
            uint64_t seed = 0;
            // Search up to 25,000 seeds per base, 140 iterations
            bool ok = search_base_from_seeds(b, 25000, 140, cert, seed);
            auto b1 = std::chrono::steady_clock::now();
            results[idx].proved = ok;
            results[idx].seed = seed;
            if (ok) results[idx].cert = std::move(cert);
            results[idx].ms = std::chrono::duration<double, std::milli>(b1 - b0).count();
        }
    };

    std::vector<std::thread> pool;
    for (unsigned t = 0; t < nthreads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    int proved_count = 0;
    for (size_t i = 0; i < bases.size(); ++i) {
        int b = bases[i];
        const auto& r = results[i];
        if (r.proved) {
            proved_count++;
            std::cout << "[PROVED] Base " << std::setw(2) << b
                      << " | Seed: " << std::setw(6) << r.seed
                      << " (" << digits_to_str(r.cert.smallest_seed.d, b) << "_" << b << ")"
                      << " | Pre: " << std::setw(2) << r.cert.preperiod_steps
                      << " | Period p=" << std::setw(2) << r.cert.period
                      << " (k -> k+" << r.cert.delta_k << ", k>=" << r.cert.valid_k0 << ")"
                      << " | " << std::fixed << std::setprecision(1) << r.ms << " ms\n"
                      << "         Gadget: " << r.cert.template_X.to_string() << "\n";
        } else {
            std::cout << "[  --  ] Base " << std::setw(2) << b
                      << " | No periodic gadget found in seeds 1..25000 ("
                      << std::fixed << std::setprecision(1) << r.ms << " ms)\n";
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "--------------------------------------------------------------------------------------------\n";
    std::cout << "Proved Lychrel existence in " << proved_count << " / " << bases.size()
              << " bases in " << std::fixed << std::setprecision(2)
              << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    return 0;
}
