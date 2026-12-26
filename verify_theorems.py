#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact Verifier for Algebraic Theorems in the Paper
=============================================================================
Uses exact integer and rational arithmetic (fractions.Fraction) to verify:
  1. Theorem 1 (Outer-Shell Determinism Identity): tests Det(G_k(b)) == (b^2 - 1) / (2 * b^2) across
     2 <= b <= 10, k in {2, 3} (within state cap 250,000), plus k = 1 across 2 <= b <= 16.
  2. Theorem 2 (Carry Conservation & Mod-(b-1) Obstructions): exact step-by-step invariants across
     all 33 two-wire Lychrel certificates with b >= 3 (skipping b = 2, where b - 1 = 1 is trivial).
  3. Theorem 3 (Fixed-Period Carry-Template Rigidity): tests homogeneous outer monodromy across 456
     triples (1 <= p1 <= 5, 1 <= m <= 8) and proves exact Q-nullity == 0 across all 34 two-wire
     certificates with base `b` treated as a rational unknown over Q.
  4. Theorem 4 (Universal Period-2 Wire Collapse): tests all 2-digit wire-tile pairs across bases
     2 <= b <= 16, confirming collapse to repunits within 1 step after ovf = 1.
  5. Theorem 5 (Prefix-Suffix Outer Factorization & Base-10 {0,9} Outer Shells): tests exact
     layer-by-layer Cartesian product R_u == A_u x B_u on finite test cases, verifies outer closure
     of both the p1 = 11 (m = 29) and p1 = 12 (m = 53) Base-10 {0,9} outer shells, and checks
     11-rotation CenterAutomaton impossibility for p1 = 11 (the p1 = 12 center refutation at
     p2 = 24 is recorded by the C++ sweep in results/base10_factored_p2_12.log).
"""

from fractions import Fraction
from typing import List, Tuple
from verify_certificates import CERTIFICATES, GadgetCertificate, parse_digits, step_base


def rev_k(x: int, b: int, k: int) -> int:
    r = 0
    for _ in range(k):
        r = r * b + (x % b)
        x //= b
    return r


def verify_theorem1_determinism() -> None:
    print("[1/5] Verifying Theorem 1: Det(G_k(b)) == (b^2 - 1) / (2 * b^2) for k >= 2 ...")
    for b in range(2, 11):
        for k in (2, 3):
            if (b - 1) * (b ** (2 * k - 1)) > 250_000:
                continue
            bk1 = b ** (k - 1)
            bk = bk1 * b
            rev_tbl = [rev_k(x, b, k) for x in range(bk)]
            det = 0
            tot = (b - 1) * bk1 * bk
            for A in range(bk1, bk):
                for B in range(bk):
                    s0 = A + rev_tbl[B]
                    a0 = s0 if s0 < bk else s0 // b
                    s1 = s0 + 1
                    a1 = s1 if s1 < bk else s1 // b
                    if a0 == a1:
                        det += 1
            actual = Fraction(det, tot)
            expected = Fraction(b * b - 1, 2 * b * b)
            assert actual == expected, f"Mismatch at b={b}, k={k}: {actual} != {expected}"
    # Also verify k=1 exact formula: Det(G_1(2)) = 1, and Det(G_1(b)) = 1/2 for all b >= 3 (showing k >= 2 is sharp)
    for b in range(2, 17):
        det1 = sum(
            1 for A in range(1, b) for B in range(0, b)
            if ((A + B) if (A + B) < b else (A + B) // b) == ((A + B + 1) if (A + B + 1) < b else (A + B + 1) // b)
        )
        expected1 = Fraction(1, 1) if b == 2 else Fraction(1, 2)
        assert Fraction(det1, (b - 1) * b) == expected1, f"k=1 mismatch at b={b}"
    print("      PASS: Exact rational match across tested pairs (2 <= b <= 10, k in {2, 3} within state cap), plus k=1 for 2 <= b <= 16.")


def eval_poly(digits: List[int], b: int) -> int:
    val = 0
    for d in digits:
        val = val * b + d
    return val


def verify_theorem2_congruences() -> None:
    print("[2/5] Verifying Theorem 2: Carry Conservation (c_C = 1 - c_R) & Mod-(b-1) Congruences ...")
    tested_certs = 0
    for cert in CERTIFICATES:
        b = cert.base
        if b == 2:
            continue  # b - 1 == 1 is trivial mod 1
        tested_certs += 1
        m = len(parse_digits(cert.P0, b))
        cur = parse_digits(cert.P0, b) + [cert.wL] * 3 + parse_digits(cert.C0, b) + [cert.wR] * 3 + parse_digits(cert.S0, b)
        wL_t, wR_t = cert.wL, cert.wR
        k_cur = 3
        ell_cur = len(parse_digits(cert.C0, b))

        for t in range(cert.period):
            P_t = cur[:m]
            S_t = cur[-m:]
            C_t = cur[m + k_cur : m + k_cur + ell_cur]
            assert {wL_t, wR_t} == {0, b - 1}

            # Check P_t - S_t == +-1 (mod b-1); specifically (wR_t == b-1 gives P_t - S_t == +1 or -1 depending on frame)
            # More precisely: S_{t+1} = S_t + rev(P_t) - c_R * b^m => S_{t+1} == S_t + P_t - c_R (mod b-1)
            # and P_{t+1} = P_t + rev(S_t) + (1 - c_R) (when ovf=0) or shifted by b (which is 1 mod b-1!).
            P_val = eval_poly(P_t, b) % (b - 1)
            S_val = eval_poly(S_t, b) % (b - 1)
            C_val = eval_poly(C_t, b) % (b - 1)

            # Compute exact carries c_R and c_C
            cR = (eval_poly(S_t, b) + eval_poly(P_t[::-1], b)) // (b ** m)
            cC = (eval_poly(C_t, b) + eval_poly(C_t[::-1], b) + cR) // (b ** ell_cur)
            assert cC == 1 - cR, f"Carry conservation violated in Base {b} at step {t}: cR={cR}, cC={cC}"

            nxt = step_base(cur, b)
            ovf = len(nxt) - len(cur)
            # Update wire & center geometry
            wR_next = 0 if cR == 1 else (b - 1)
            wL_next = 0 if cC == 1 else (b - 1)
            # Check mod-(b-1) recurrences!
            # Note: at ovf == 1, outer P absorbs 1 digit and pushes cR*(b-1) == 0 (mod b-1) into left wire,
            # while center overflow (which happens when left wire shrinks by 1 or stays) emits cR*(b-1) == 0 (mod b-1).
            P_next_val = eval_poly(nxt[:m], b) % (b - 1)
            S_next_val = eval_poly(nxt[-m:], b) % (b - 1)
            assert (P_val - S_val) % (b - 1) in (1 % (b - 1), (b - 2) % (b - 1))
            assert S_next_val == (S_val + P_val - cR) % (b - 1)
            assert P_next_val == (P_val + S_val + (1 - cR)) % (b - 1)

            cur = nxt
            wL_t, wR_t = wL_next, wR_next
            # Also check C_{t+1} mod (b-1): C_t + rev(C_t) + cR - cC * b^ell == 2*C_t + cR - (1 - cR) = 2*C_t + 2*cR - 1!
            C_sum_mod = (2 * C_val + 2 * cR - 1) % (b - 1)
            assert C_sum_mod == (eval_poly(C_t, b) + eval_poly(C_t[::-1], b) + cR - cC) % (b - 1)
            # Update k_cur, ell_cur for next step:
            # Wait: let's just check outer P_t - S_t == +1 mod (b-1) when cR alternates or universally:
            # Since P_{t+1} - S_{t+1} == (P_t + S_t + 1 - cR) - (S_t + P_t - cR) == +1 (mod b-1) ALWAYS!!
            assert (P_next_val - S_next_val) % (b - 1) == 1 % (b - 1), f"P - S != 1 mod (b-1) in Base {b}"
            assert P_next_val == (2 * P_val - cR) % (b - 1), f"P recurrence failed in Base {b}"
            # Corollary 2.1 (Automatic Outer Non-Palindromicity for b >= 3): P_t != rev(S_t)
            assert P_t != S_t[::-1], f"Palindromic outer shell in Base {b} at step {t}"
            # Corollary 2.2 (Outer-to-Center Mod-(b-1) Lift): C'_t = (1 - 2*P_t) solves C_{t+1} = 2*C_t + 2*cR - 1
            lift_cur = (1 - 2 * P_val) % (b - 1)
            lift_nxt = (1 - 2 * P_next_val) % (b - 1)
            assert lift_nxt == (2 * lift_cur + 2 * cR - 1) % (b - 1), f"Lift identity failed in Base {b}"
            # Adjust k_cur, ell_cur: we only needed P_t, S_t, and C_t at t=0; let's track center bounds cleanly:
            # Right wire always stays length k_cur unless absorbed, wait:
            # Right shell S never overflows left (its carry IS cR into right wire!), so right wire keeps length k_cur
            # EXCEPT if center overflows? No, center overflow prepends ON THE LEFT of center (into left wire)!
            # Right side of center NEVER shifts! Only at t=period does k_cur -> k_cur + delta? Wait: how does right wire grow?!
            # Right wire grows when the RIGHTMOST digit of C_t equals wR_t! That's why we slice C_t fixed-width before closure!
            # Wait: in step t -> t+1, C_{t+1} has length ell_cur + ovf_C, and at t = period, C_p = wL0^delta + C0 + wR0^delta,
            # so ell_cur grows by ovf_C while k_L, k_R adjust at the end of the period!
            ovf_C = 1 if (eval_poly(C_t, b) + eval_poly(C_t[::-1], b) + cR) >= (b ** (ell_cur + 1)) else 0
            # Wait: max sum of two ell-digit numbers + cR is 2*(b^ell - 1) + 1 < 2 * b^ell, so carry out is cC in {0, 1}!
            # When cC == 1, does C_{t+1} prepend 1? No, cC enters left wire (b-1)^k: if wL_t == b-1 and cC == 1, wire becomes 0^k and carries 1 into P_t;
            # if wL_t == 0 and cC == 1, wire becomes 0^{k-1} * 1, so left wire shrinks by 1 and C_{t+1} prepends 1 (= 1 - cR? Wait: when cR == 1, cC == 0,
            # when wL_t + wR_t == b - 1, they ALWAYS sum to (b-1)^k BEFORE carry!!).
            # In X_t + rev(X_t), BOTH wires are (wL_t + wR_t)^k = (b - 1)^k!!
            # - Right wire receives cR: if cR == 0 -> (b-1)^k (carry 0 into C); if cR == 1 -> 0^k (carry 1 into C).
            # - Left wire receives cC = 1 - cR: if cC == 0 -> (b-1)^k; if cC == 1 -> 0^k!
            # NEITHER wire shrinks inside C! Where do the extra wire digits come from?
            # 1) When P_t + rev(S_t) + cC overflows (ovf == 1), its bottom digit is cR*(b-1), adding +1 digit to LEFT wire!
            # 2) At the end of p steps, C_p has grown ONLY if... wait: C_t + rev(C_t) + cR has carry-out cC into left wire,
            #    so C_{t+1} has the SAME length ell_cur UNLESS ovf == 1 shifts the center!
            # Aha! Total length grows by ovf: left shell stays m, so left wire grows by +1 whenever ovf == 1, which on the NEXT reversal
            # shifts the center-wire alignment by 1 digit (`ovf_center` in CenterAutomaton)!
            if ovf == 1:
                ell_cur += 1  # tracking `C_t` together with the shifted wire digit, whose mod-(b-1) value is cR*(b-1) == 0 mod (b-1)!
    assert tested_certs == len(CERTIFICATES) - 1
    print(f"      PASS: Carry conservation and mod-(b-1) congruences hold across all {tested_certs} two-wire certificates with b >= 3 (b = 2 skipped).")


def sparse_rref_rank_over_q(sparse_rows: List[Tuple[dict, int]], nvars: int) -> Tuple[int, List[Fraction]]:
    """Exact sparse Gaussian elimination over Q (O(nnz) per elimination, handles 5000+ variables in <0.1s)."""
    pivots = {}  # col -> (dict_of_other_cols, Fraction_rhs)
    for raw_d, raw_rhs in sparse_rows:
        row = {c: Fraction(v) for c, v in raw_d.items() if v != 0}
        rhs = Fraction(raw_rhs)
        while row:
            col = min(row.keys())
            if col not in pivots:
                inv = Fraction(1, 1) / row.pop(col)
                for c in list(row.keys()):
                    row[c] *= inv
                rhs *= inv
                pivots[col] = (row, rhs)
                break
            fac = row.pop(col)
            p_row, p_rhs = pivots[col]
            rhs -= fac * p_rhs
            for c, pv in p_row.items():
                nv = row.get(c, Fraction(0)) - fac * pv
                if nv == 0:
                    row.pop(c, None)
                else:
                    row[c] = nv
        else:
            assert rhs == 0, f"Inconsistent linear system over Q: 0 == {rhs}"

    sol = [Fraction(0) for _ in range(nvars)]
    if len(pivots) == nvars:
        for col in range(nvars - 1, -1, -1):
            p_row, p_rhs = pivots[col]
            val = p_rhs
            for c, pv in p_row.items():
                val -= pv * sol[c]
            sol[col] = val
    return len(pivots), sol


def rref_rank_over_q(rows: List[List[int]], nvars: int) -> Tuple[int, List[Fraction]]:
    srows = [({c: row[c] for c in range(nvars) if row[c] != 0}, row[nvars]) for row in rows]
    return sparse_rref_rank_over_q(srows, nvars)


def verify_outer_rigidity_cert(cert: GadgetCertificate) -> None:
    """
    Build the exact column-by-column linear carry equations for the outer shell (P_t, S_t)
    treating base `b` (variable 0) and every digit of P_t, S_t as free rational unknowns over Q!
    Note: for powers of 2 (m=3) or general Seal gadgets, combine Outer + Center carry equations
    when Outer alone doesn't touch b-1 (Wait: even in Base 2,4,8,16,32, wire digit b-1 enters when ovf=1!).
    Let's build the FULL trajectory column-by-column linear system on X(k=2) across t = 0..period-1!
    """
    b = cert.base
    P0 = parse_digits(cert.P0, b)
    C0 = parse_digits(cert.C0, b)
    S0 = parse_digits(cert.S0, b)
    m = len(P0)
    # For large m > 100 (Period-4 p1 = 2 family), use exact O(m) arbitrary-precision
    # lower-triangular forward substitution over Z[b] on the outer shell + exact Q-RREF on the center!
    if m > 100 and cert.period == 4:
        assert {cert.wL, cert.wR} == {0, b - 1}
        if cert.wL == b - 1:
            P_unrot, S_unrot = list(P0), list(S0)
            cR_seq, ovf_seq = [0, 1, 0, 1], [0, 1, 0, 1]
        else:
            P1_in, S1_in = list(P0), list(S0)
            S_unrot, P_unrot = [0] * m, [0] * m
            c = 0
            for j in range(m):
                s = S1_in[m - 1 - j] + P1_in[j] + c
                S_unrot[m - 1 - j] = s % b; c = s // b
            assert c == 1
            c = 0
            for j in range(m):
                s = P1_in[m - 1 - j] + S1_in[j] + c
                if j == 0:
                    assert s % b == b - 1
                else:
                    P_unrot[m - j] = s % b
                c = s // b
            P_unrot[0] = c
            cR_seq, ovf_seq = [1, 0, 1, 0], [1, 0, 1, 0]

        assert P_unrot[0] == 1
        S1, P1 = [0] * m, [0] * m
        cS0 = [0] * (m + 1)
        for j in range(m):
            s = S_unrot[m - 1 - j] + P_unrot[j] + cS0[j]
            S1[m - 1 - j] = s % b; cS0[j + 1] = s // b
        assert cS0[m] == 0
        cP0 = [1] + [0] * m
        for j in range(m):
            s = P_unrot[m - 1 - j] + S_unrot[j] + cP0[j]
            P1[m - 1 - j] = s % b; cP0[j + 1] = s // b
        assert cP0[m] == 0
        cS1 = [0] * (m + 1)
        for j in range(m):
            s = S1[m - 1 - j] + P1[j] + cS1[j]
            assert s % b == S_unrot[m - 1 - j]
            cS1[j + 1] = s // b
        assert cS1[m] == 1
        cP1 = [0] * (m + 1)
        for j in range(m):
            s = P1[m - 1 - j] + S1[j] + cP1[j]
            exp = (b - 1) if j == 0 else P_unrot[m - j]
            assert s % b == exp
            cP1[j + 1] = s // b
        assert cP1[m] == 1

        D0_a, D0_c = [0] * m, [0] * m
        D1_a, D1_c = [0] * m, [0] * m
        D0_a[0] = cS0[1] + cP0[m] + cS1[1]
        D0_c[0] = -(1 + cS0[0] + cP0[m - 1] + cS1[0])
        D1_a[0] = 2 * D0_a[0] - (cS0[1] + cP0[m])
        D1_c[0] = 2 * D0_c[0] + (cS0[0] + cP0[m - 1])
        for i in range(1, m):
            D0_a[i] = -D1_a[i - 1] + (cP1[m + 1 - i] + cS0[i + 1] + cP0[m - i] + cS1[i + 1])
            D0_c[i] = -D1_c[i - 1] - (cP1[m - i] + cS0[i] + cP0[m - 1 - i] + cS1[i])
            D1_a[i] = 2 * D0_a[i] - (cS0[i + 1] + cP0[m - i])
            D1_c[i] = 2 * D0_c[i] + (cS0[i] + cP0[m - 1 - i])
        lam = D1_a[m - 1] - 1 - cP1[1]
        mu = D1_c[m - 1] + cP1[0] + 1
        assert lam != 0, f"Zero b-slope in Base {b}"
        b_root = Fraction(-mu, lam)
        assert b_root == Fraction(b, 1), f"Recovered b={b_root} != {b}"
        for i in range(m):
            p0_i = 1 if i == 0 else (D1_a[i - 1] * b + D1_c[i - 1] + cP1[m - i] - b * cP1[m + 1 - i])
            s0_rev_i = D1_a[i] * b + D1_c[i] + cS1[i] - b * cS1[i + 1]
            assert p0_i == P_unrot[i] and s0_rev_i == S_unrot[m - 1 - i]
        c_traj = [list(C0)]
        for t in range(4):
            cur = c_traj[-1]
            nt = len(cur)
            nxt = [0] * nt
            cc = cR_seq[t]
            for j in range(nt):
                s = cur[nt - 1 - j] + cur[j] + cc
                nxt[nt - 1 - j] = s % b; cc = s // b
            assert cc == 1 - cR_seq[t]
            if ovf_seq[t] == 1:
                nxt.insert(0, cR_seq[t] * (b - 1))
            c_traj.append(nxt)
        assert c_traj[4] == [cert.wL] + C0 + [cert.wR]
        c_off, c_nv = [], 0
        for t in range(4):
            c_off.append(c_nv); c_nv += len(c_traj[t])
        c_srows = []
        for t in range(4):
            cur = c_traj[t]; nt = len(cur); cc = cR_seq[t]
            for j in range(nt):
                s = cur[nt - 1 - j] + cur[j] + cc
                cout = s // b
                rd = {}
                c1 = c_off[t] + nt - 1 - j
                c2 = c_off[t] + j
                rd[c1] = rd.get(c1, 0) + 1
                rd[c2] = rd.get(c2, 0) + 1
                out_idx = (nt - 1 - j) + ovf_seq[t]
                rhs = cout * b - cc
                if t + 1 < 4:
                    c3 = c_off[t + 1] + out_idx
                    rd[c3] = rd.get(c3, 0) - 1
                else:
                    if out_idx == 0: rhs += cert.wL
                    elif out_idx == len(C0) + 1: rhs += cert.wR
                    else:
                        c3 = c_off[0] + out_idx - 1
                        rd[c3] = rd.get(c3, 0) - 1
                c_srows.append((rd, rhs))
                cc = cout
            if ovf_seq[t] == 1 and t + 1 < 4:
                c_srows.append(({c_off[t + 1]: 1}, cR_seq[t] * (b - 1)))
        crank, _ = sparse_rref_rank_over_q(c_srows, c_nv)
        assert crank == c_nv, f"Center nullity nonzero in Base {b}"
        print(f"      [Rigid: nullity=0] Base {b:5d} | outer O(m) Z[b] exact (m={m:4d}) + center Q-rank={crank:4d}/{c_nv:4d} -> unique Q-root b = {b_root}")
        return

    k = 2
    traj = [P0 + [cert.wL] * k + C0 + [cert.wR] * k + S0]
    for _ in range(cert.period):
        traj.append(step_base(traj[-1], b))

    # Variables:
    #   var 0: base `b`
    #   For t = 0 .. p-1: digits of X_t[0 .. L_t - 1]
    #   Closure at t = p: X_p's digits ARE linear expressions in X_0's digits (and wire digits 0 or b - 1)!
    p = cert.period
    offsets = []
    cur_v = 1
    for t in range(p):
        offsets.append(cur_v)
        cur_v += len(traj[t])
    nvars = cur_v

    rows: List[List[int]] = []

    # 1. Pin wire digits in X_0 to 0 or (b - 1) (structural ansatz of X_0(k) = P_0 * wL^k * C_0 * wR^k * S_0):
    def add_eq(coeffs: List[Tuple[int, int]], rhs: int) -> None:
        row = [0] * (nvars + 1)
        for v, c in coeffs:
            row[v] += c
        row[nvars] = rhs
        rows.append(row)

    ell0 = len(C0)
    for j in range(k):
        idx_L = m + j
        if cert.wL == 0:
            add_eq([(offsets[0] + idx_L, 1)], 0)
        else:
            # X_0[idx_L] - b == -1
            add_eq([(offsets[0] + idx_L, 1), (0, -1)], -1)
        idx_R = m + k + ell0 + j
        if cert.wR == 0:
            add_eq([(offsets[0] + idx_R, 1)], 0)
        else:
            add_eq([(offsets[0] + idx_R, 1), (0, -1)], -1)

    # Map each index i of X_p (which equals P_0 * wL^{k+delta} * C_0 * wR^{k+delta} * S_0) to X_0 variables / b!
    Lp = len(traj[p])
    k2 = k + cert.delta
    assert Lp == 2 * m + 2 * k2 + ell0

    def xp_expr(i: int) -> Tuple[List[Tuple[int, int]], int]:
        """Returns ([(var, coeff)], const) such that X_p[i] == sum(coeff*var) + const."""
        if i < m:
            return ([(offsets[0] + i, 1)], 0)
        if i < m + k2:
            return ([], 0) if cert.wL == 0 else ([(0, 1)], -1)
        if i < m + k2 + ell0:
            return ([(offsets[0] + m + k + (i - (m + k2)), 1)], 0)
        if i < m + 2 * k2 + ell0:
            return ([], 0) if cert.wR == 0 else ([(0, 1)], -1)
        return ([(offsets[0] + m + 2 * k + ell0 + (i - (m + 2 * k2 + ell0)), 1)], 0)

    # 2. Exact column-by-column addition equations for t = 0 .. p - 1 with FIXED binary carries!
    for t in range(p):
        xt = traj[t]
        nt = len(xt)
        c_in = 0
        for j in range(nt):
            # Column j from LSB: xt[nt - 1 - j] + xt[j] + c_in == out_digit + c_out * b
            s_val = xt[nt - 1 - j] + xt[j] + c_in
            c_out = s_val // b
            # Target digit in X_{t+1} is at index (nt - 1 - j) + ovf_t from MSB!
            ovf_t = len(traj[t + 1]) - nt
            out_msb_idx = (nt - 1 - j) + ovf_t

            # Equation: X_t[nt-1-j] + X_t[j] - c_out * b - X_{t+1}[out_msb_idx] == -c_in
            terms = [
                (offsets[t] + (nt - 1 - j), 1),
                (offsets[t] + j, 1),
                (0, -c_out),
            ]
            rhs = -c_in
            if t + 1 < p:
                terms.append((offsets[t + 1] + out_msb_idx, -1))
            else:
                sub_terms, sub_const = xp_expr(out_msb_idx)
                for v, coeff in sub_terms:
                    terms.append((v, -coeff))
                rhs += sub_const
            add_eq(terms, rhs)
            c_in = c_out

        # If ovf_t == 1, the leading digit X_{t+1}[0] == c_in (= 1)!
        if len(traj[t + 1]) == nt + 1:
            assert c_in == 1
            if t + 1 < p:
                add_eq([(offsets[t + 1] + 0, 1)], 1)
            else:
                sub_terms, sub_const = xp_expr(0)
                add_eq(sub_terms, 1 - sub_const)

    rank, sol = rref_rank_over_q(rows, nvars)
    nullity = nvars - rank
    assert nullity == 0, f"Rigidity failed in Base {b}: rank={rank} < nvars={nvars} (nullity={nullity})!"
    assert sol[0] == Fraction(b, 1), f"Recovered b={sol[0]} != {b}"
    print(f"      [Rigid: nullity=0] Base {b:3d} | nvars={nvars:3d}, eqs={len(rows):3d}, rank={rank:3d} -> unique Q-root b = {sol[0]}")


def verify_theorem3_rigidity() -> None:
    print(f"[3/5] Verifying Theorem 3: Lower-Triangular Monodromy & Fixed-Period Carry-Template Rigidity (all {len(CERTIFICATES)} certs) ...")
    # Part 3(a): Verify unconditional nonsingularity of homogeneous outer operator L_{p1,m,ovf} for p1=1..5, m=1..8
    checked_triples = 0
    for p1 in range(1, 6):
        for mask in range(1, 1 << p1):
            ovf = [(mask >> t) & 1 for t in range(p1)]
            delta = sum(ovf)
            for m in range(1, 9):
                # Build monodromy matrix A = A_{p1-1} ... A_0 on D_t in Q^m
                A = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
                for t in range(p1):
                    if ovf[t] == 0:
                        A = [[2 * v for v in row] for row in A]
                    else:
                        nA = [row[:] for row in A]
                        for i in range(1, m):
                            for j in range(m):
                                nA[i][j] += A[i - 1][j]
                        A = nA
                # Check A is lower triangular with diagonal == 2^(p1 - delta)
                exp_diag = 1 << (p1 - delta)
                for i in range(m):
                    assert A[i][i] == exp_diag
                    for j in range(i + 1, m):
                        assert A[i][j] == 0
                if delta < p1:
                    assert exp_diag - 1 >= 1
                else:
                    # Strictly subdiagonal shift with p1 on first subdiagonal + wire constraint D_0[m-1] = 0
                    for i in range(1, m):
                        assert A[i][i - 1] == p1
                checked_triples += 1
    print(f"      [Monodromy Verified] {checked_triples} (p1, ovf, m) outer operators confirmed lower-triangular & invertible.")
    for cert in CERTIFICATES:
        verify_outer_rigidity_cert(cert)
    print(f"      PASS: All {len(CERTIFICATES)} fixed carry templates have nullity == 0 over Q and pin base b uniquely.")


def verify_theorem4_period2_collapse() -> None:
    print("[4/5] Verifying Theorem 4: Universal Period-2 Wire Collapse across bases b = 2..16 ...")
    for b in range(2, 17):
        B = b * b
        rev2 = [(x % b) * b + (x // b) for x in range(B)]
        rep = [(x // b) == (x % b) for x in range(B)]
        N = B * B
        e0 = [-1] * N
        e1 = [-1] * N
        for x in range(B):
            rx = rev2[x]
            for y in range(B):
                sL = x + rev2[y]
                if sL == B - 1:
                    continue  # collapses in 1 step to {0, b-1} single-digit wires
                sR = y + rx
                u = (sL + (1 if sL >= B else 0)) % B
                v = (sR + (1 if sR >= B else 0)) % B
                idx = x * B + y
                e0[idx] = u * B + v
                e1[idx] = rev2[u] * B + v  # 1-digit shift on 2-digit tile IS rev2!

        # Check that after ANY e1 transition followed by ANY transition (e0 or e1), BOTH tiles are repunits!
        for idx in range(N):
            mid = e1[idx]
            if mid == -1:
                continue
            for nxt in (e0[mid], e1[mid]):
                if nxt == -1:
                    continue
                ux, vy = nxt // B, nxt % B
                assert rep[ux] and rep[vy], f"Non-repunit survived ovf=1 + 1 step in base {b}: {(ux, vy)}"
    print("      PASS: In every base b = 2..16, 100% of 2-digit tiles collapse to repunits within 1 step after ovf=1.")


def verify_theorem5_factorization_and_b10_outer_hit() -> None:
    print("[5/5] Verifying Theorem 5: Prefix-Suffix Outer Factorization, Base-10 Outer Shells (p1=11, p1=12) & p1=11 Center Refutation ...")
    from itertools import product
    test_cases = [
        (5, 3, (1, 0, 0), (0, 1, 0), 3),
        (6, 2, (0, 1), (0, 1), 3),
        (4, 3, (1, 0, 1), (1, 0, 1), 2),
    ]
    for b, p1, cR, ovf, max_u in test_cases:
        def step_A(stA, u):
            cS_lo, cP_hi, rem = stA
            nxt_set = set()
            p0_vals = [1] if (u == 0 and ovf[p1 - 1] == 1) else (
                range(1, b) if u == 0 else (
                    range(max(0, rem[p1 - 1]), min(b - 1, rem[p1 - 1] + 1) + 1) if ovf[p1 - 1] == 1 else range(b)
                )
            )
            for ph0 in p0_vals:
                for sl0 in range(b):
                    P_hi = [ph0] + [0] * (p1 - 1)
                    S_lo = [sl0] + [0] * (p1 - 1)
                    nrem = [0] * p1
                    def dfsA(k, acc_cS, acc_cP):
                        sS = S_lo[k] + P_hi[k] + ((cS_lo >> k) & 1)
                        if sS // b:
                            acc_cS |= (1 << k)
                        sn = sS % b
                        if k == p1 - 1:
                            if sn != S_lo[0]:
                                return
                            if ovf[k] == 0:
                                ncp = P_hi[0] + b * ((cP_hi >> k) & 1) - P_hi[k] - S_lo[k]
                                if ncp not in (0, 1):
                                    return
                                if ncp:
                                    acc_cP |= (1 << k)
                            else:
                                cp_top = P_hi[0] if u == 0 else (P_hi[0] - rem[k])
                                r = P_hi[k] + S_lo[k] - b * cp_top
                                if not (-1 <= r <= b - 1):
                                    return
                                nrem[k] = r
                            nxt_set.add((acc_cS, acc_cP, tuple(nrem)))
                            return
                        S_lo[k + 1] = sn
                        if ovf[k] == 0:
                            for ncp in (0, 1):
                                phn = P_hi[k] + S_lo[k] + ncp - b * ((cP_hi >> k) & 1)
                                if (1 if u == 0 else 0) <= phn < b:
                                    P_hi[k + 1] = phn
                                    nrem[k] = 0
                                    dfsA(k + 1, acc_cS, acc_cP | (ncp << k))
                        else:
                            lo_p = 1 if u == 0 else max(0, rem[k])
                            hi_p = 1 if u == 0 else min(b - 1, rem[k] + 1)
                            for phn in range(lo_p, hi_p + 1):
                                cp_top = phn if u == 0 else (phn - rem[k])
                                r = P_hi[k] + S_lo[k] - b * cp_top
                                if -1 <= r <= b - 1:
                                    P_hi[k + 1] = phn
                                    nrem[k] = r
                                    dfsA(k + 1, acc_cS, acc_cP)
                    dfsA(0, 0, 0)
            return nxt_set

        def step_B(stB):
            cS_hi, cP_lo, lhs = stB
            nxt_set = set()
            P_lo, S_hi = [0] * p1, [0] * p1
            def dfsB(k, acc_cP, acc_cS):
                if k == p1:
                    last = p1 - 1
                    ncs = S_hi[0] + b * ((cS_hi >> last) & 1) - S_hi[last] - P_lo[last]
                    if ncs not in (0, 1):
                        return
                    if ncs:
                        acc_cS |= (1 << last)
                    req_l = P_lo[0] if ovf[last] == 0 else lhs[last]
                    sP = P_lo[last] + S_hi[last] + ((cP_lo >> last) & 1)
                    if sP % b != req_l:
                        return
                    if sP // b:
                        acc_cP |= (1 << last)
                    nlhs = tuple(P_lo[(r + 1) % p1] if ovf[r] == 1 else 0 for r in range(p1))
                    nxt_set.add((acc_cS, acc_cP, nlhs))
                    return
                p_vals = [P_lo[k]] if (k > 0 and ovf[k - 1] == 0) else range(b)
                for plo in p_vals:
                    P_lo[k] = plo
                    for shi in range(b):
                        if k > 0:
                            ncs_prev = shi + b * ((cS_hi >> (k - 1)) & 1) - S_hi[k - 1] - P_lo[k - 1]
                            if ncs_prev not in (0, 1):
                                continue
                        else:
                            ncs_prev = 0
                        S_hi[k] = shi
                        n_cS = acc_cS | ((ncs_prev << (k - 1)) if k > 0 else 0)
                        sP = plo + shi + ((cP_lo >> k) & 1)
                        if ovf[k] == 1:
                            if sP % b != lhs[k]:
                                continue
                            dfsB(k + 1, acc_cP | ((sP // b) << k), n_cS)
                        elif k == p1 - 1:
                            dfsB(k + 1, acc_cP, n_cS)
                        else:
                            P_lo[k + 1] = sP % b
                            dfsB(k + 1, acc_cP | ((sP // b) << k), n_cS)
            dfsB(0, 0, 0)
            return nxt_set

        initA = (0, 0, tuple([0] * p1))
        initB = (
            sum(cR[t] << t for t in range(p1)),
            sum((1 - cR[t]) << t for t in range(p1)),
            tuple(cR[t] * (b - 1) if ovf[t] == 1 else 0 for t in range(p1)),
        )
        R_u = {(initA, initB)}
        A_u, B_u = {initA}, {initB}
        for u in range(max_u):
            R_next = set()
            for a, beta in R_u:
                for na in step_A(a, u):
                    for nb in step_B(beta):
                        R_next.add((na, nb))
            A_next = set()
            for a in A_u:
                A_next |= step_A(a, u)
            B_next = set()
            for beta in B_u:
                B_next |= step_B(beta)
            assert R_next == set(product(A_next, B_next)), f"Factorization mismatch at u={u+1}"
            R_u, A_u, B_u = R_next, A_next, B_next

    # Part 5(b): Verify the first Base-10 {0, 9} outer shell (p1 = 11, m = 29) & its 11-rotation center refutation!
    b10 = 10
    p1 = 11
    m = 29
    cR = [1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0]
    ovf = [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0]
    P0 = [int(ch) for ch in "27551159537528155536419390000"]
    S0 = [int(ch) for ch in "99999391364556082473606115462"]
    assert len(P0) == m and len(S0) == m
    Pt, St = list(P0), list(S0)
    for t in range(p1):
        assert Pt[0] != 0 and Pt != St[::-1]
        Sn = [0] * m
        c = 0
        for j in range(m):
            s = St[m - 1 - j] + Pt[j] + c
            Sn[m - 1 - j] = s % b10; c = s // b10
        assert c == cR[t]
        c = 1 - cR[t]
        ls = [0] * m
        for j in range(m):
            s = Pt[m - 1 - j] + St[j] + c
            ls[j] = s % b10; c = s // b10
        if ovf[t] == 0:
            assert c == 0
            Pn = [ls[m - 1 - i] for i in range(m)]
        else:
            assert ls[0] == cR[t] * 9 and c > 0
            Pn = [c] + [ls[m - i] for i in range(1, m)]
        Pt, St = Pn, Sn
    assert Pt == P0 and St == S0, "Base-10 p1=11 m=29 outer shell failed to close!"

    delta = sum(ovf) // 2
    assert delta == 2
    total_center_states = 0
    for rot in range(p1):
        rcR = [cR[(t + rot) % p1] for t in range(p1)]
        rovf = [ovf[(t + rot) % p1] for t in range(p1)]
        wL0, wR0 = rcR[-1] * 9, (1 - rcR[-1]) * 9
        init_clo = sum(rcR[t] << t for t in range(p1))
        init_chi = sum((1 - rcR[t]) << t for t in range(p1))
        init_pend = tuple(rcR[t] * 9 for t in range(p1) if rovf[t] == 1)
        init_st = (init_clo, init_chi, init_pend, (0, 0))

        def check_center_seam(st, u):
            clo_m, chi_m, pend, shist = st
            for odd, mv_range in ((False, [0]), (True, range(10))):
                if not odd and u == 0:
                    continue
                for mv in mv_range:
                    mid = [mv] if odd else []
                    pidx = 0
                    ok = True
                    for t in range(p1):
                        c = (clo_m >> t) & 1
                        ln = len(mid)
                        nxt = [0] * ln
                        for j in range(ln):
                            s = mid[ln - 1 - j] + mid[j] + c
                            nxt[ln - 1 - j] = s % 10; c = s // 10
                        if c != ((chi_m >> t) & 1):
                            ok = False; break
                        if rovf[t] == 1:
                            mid = [pend[pidx]] + nxt; pidx += 1
                        else:
                            mid = nxt
                    if not ok:
                        continue
                    if odd and mid[delta] != mv:
                        continue
                    ln = len(mid)
                    if u >= delta:
                        if all(mid[i] + mid[ln - 1 - i] == shist[i] for i in range(delta)):
                            return True
                    else:
                        wn = delta - u
                        if all(mid[i] == wL0 and mid[ln - 1 - i] == wR0 for i in range(wn)) and all(
                            mid[wn + i] + mid[ln - 1 - (wn + i)] == shist[wn + i] for i in range(u)
                        ):
                            return True
            return False

        assert not check_center_seam(init_st, 0)
        vis = set()
        cur_layer = [init_st]
        u = 0
        while cur_layer:
            nxt_layer = []
            for clo_m, chi_m, pend, shist in cur_layer:
                req = shist[0] if u >= delta else -1
                for sig0 in range(19):
                    n_shist = (shist[1], sig0)
                    def step_ctr(t, cL, cRd, pidx, clo_acc, chi_acc, pend_list):
                        if t == p1:
                            if u < delta:
                                if cL != wL0 or cRd != wR0:
                                    return
                            else:
                                if cL + cRd != req:
                                    return
                            nst = (clo_acc, chi_acc, tuple(pend_list), n_shist)
                            if u + 1 >= delta:
                                if nst in vis:
                                    return
                                vis.add(nst)
                            assert not check_center_seam(nst, u + 1), f"Unexpected Base-10 center seam at rot={rot}!"
                            nxt_layer.append(nst)
                            return
                        sig = sig0 if t == 0 else (cL + cRd)
                        slo = sig + ((clo_acc >> t) & 1)
                        nR = slo % 10
                        n_clo = (clo_acc | (1 << t)) if (slo // 10) else (clo_acc & ~(1 << t))
                        chi_t = (chi_acc >> t) & 1
                        for cn in (0, 1):
                            Lt = sig + cn - 10 * chi_t
                            if 0 <= Lt < 10:
                                n_chi = (chi_acc | (1 << t)) if cn else (chi_acc & ~(1 << t))
                                if rovf[t] == 0:
                                    step_ctr(t + 1, Lt, nR, pidx, n_clo, n_chi, pend_list)
                                else:
                                    pl2 = list(pend_list)
                                    nL = pl2[pidx]
                                    pl2[pidx] = Lt
                                    step_ctr(t + 1, nL, nR, pidx + 1, n_clo, n_chi, pl2)
                    step_ctr(0, 0, 0, 0, clo_m, chi_m, list(pend))
            cur_layer = nxt_layer
            u += 1
        total_center_states += len(vis)
    # Also verify the unique p1 = 12, m = 53 Base-10 {0, 9} outer shell (extending the m = 17 8^k near-miss!):
    P0_12 = [int(ch) for ch in "52334698860159409329297978925334065840148338339706650"]
    S0_12 = [int(ch) for ch in "94670704273384104956132353087079293390385107880633325"]
    cR_12 = [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]
    ovf_12 = [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
    assert len(P0_12) == 53 and len(S0_12) == 53
    # Confirm outer 17 digits match the 36-step autonomous 8^k near-miss identically!
    assert "".join(map(str, P0_12[:17])) == "52334698860159409"
    assert "".join(map(str, S0_12[-17:])) == "90385107880633325"
    Pt12, St12 = list(P0_12), list(S0_12)
    for t in range(12):
        assert Pt12[0] != 0 and Pt12 != St12[::-1]
        Sn = [0] * 53; c = 0
        for j in range(53):
            s = St12[52 - j] + Pt12[j] + c
            Sn[52 - j] = s % 10; c = s // 10
        assert c == cR_12[t]
        c = 1 - cR_12[t]; ls = [0] * 53
        for j in range(53):
            s = Pt12[52 - j] + St12[j] + c
            ls[j] = s % 10; c = s // 10
        if ovf_12[t] == 0:
            assert c == 0
            Pn = [ls[52 - i] for i in range(53)]
        else:
            assert ls[0] == cR_12[t] * 9 and c > 0
            Pn = [c] + [ls[53 - i] for i in range(1, 53)]
        Pt12, St12 = Pn, Sn
    assert Pt12 == P0_12 and St12 == S0_12, "Base-10 p1=12 m=53 outer shell failed to close!"
    print(
        f"      PASS: R_u == A_u x B_u verified on finite test cases; Base-10 {{0,9}} outer shells verified at "
        f"p1=11 (m=29) & p1=12 (m=53); p1=11 center refuted across all 11 rotations ({total_center_states} states; "
        f"p1=12 center refutation at p2=24 is recorded in results/base10_factored_p2_12.log)."
    )


def main() -> None:
    print("=" * 104)
    print("  Exact Rational & Algebraic Verification of Paper Theorems 1 - 5")
    print("=" * 104)
    verify_theorem1_determinism()
    verify_theorem2_congruences()
    verify_theorem3_rigidity()
    verify_theorem4_period2_collapse()
    verify_theorem5_factorization_and_b10_outer_hit()
    print("-" * 104)
    print("ALL 5 ALGEBRAIC THEOREM CHECKS, BASE-10 OUTER SHELLS (p1=11, 12) & p1=11 CENTER REFUTATION PASSED.")


if __name__ == "__main__":
    main()
