# Width-Independent Markov Automata for Lychrel Gadgets

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25632130.svg)](https://doi.org/10.5281/zenodo.25632130)

**Author:** David E. Andersen  
**Repository:** `https://github.com/davidx/lychrel-markov-automata`  
**Archived `v1.0.0` Release DOI:** [10.5281/zenodo.25632130](https://doi.org/10.5281/zenodo.25632130) (`v1.0.0`)

*Correction note:* This branch revises historical attribution and verification-scope descriptions relative to the archived `v1.0.0` release while keeping all 35 certificate digit strings, solver code, and research logs unchanged.

Self-contained research manuscript, formal verification suite, and portable C++20 compute package for **Lychrel gadgets** across positional bases $b \ge 2$—including **Base 10 (the 196 Problem)**.

Zero external libraries are required: every C++ solver compiles with standard `g++` or `clang++` (`-std=c++20 -O3 -pthread`), and both formal verifiers use only the Python 3 standard library (`fractions.Fraction` and exact arbitrary-precision integers).

---

## Package Layout

```text
.
├── CITATION.cff                    # Citation metadata for the archived v1.0.0 release
├── LICENSE                         # MIT open-source license
├── Makefile                        # Portable macOS (arm64/x86_64) & Linux (x86_64/aarch64) build + verification targets
├── README.md                       # Master package guide & reproduction runbook
├── SHA256SUMS.txt                  # Current SHA-256 manifest for the 31 tracked package files (not timestamped)
├── verify_certificates.py          # Standalone inductive + wire-invariance verifier for 35 certificates in 34 bases (<1.0s)
├── verify_theorems.py              # Exact Q-arithmetic / algebraic verifier for Paper Theorems 1-5 (~8s)
├── archive/
│   └── ecd5bc7/                    # Historical OpenTimestamps proofs binding commit ecd5bc7 (SHA256SUMS.txt.ots & paper/manuscript.pdf.ots)
├── data/
│   └── certificates_extended.json  # Machine-readable digit certificates for bases 1538..56762
├── paper/
│   ├── manuscript.tex              # Publication-grade amsart LaTeX manuscript (complete proofs & tables)
│   └── manuscript.pdf              # Compiled publication PDF
├── results/                        # Full verification & 192-vCPU sweep logs reproducing Tables 1-4
├── scripts/
│   └── run_cloud_sweeps.sh         # Turnkey Linux/macOS cloud CPU launcher
└── src/
    ├── outer_shell.cpp             # Exact 1-bit outer-shell graph G_k(b) analyzer (Det(b) & Traps = 0 up to 34.4B states)
    ├── dual_automaton_prover.cpp   # Decoupled width-independent OuterAutomaton + CenterAutomaton solver
    ├── factored_stage3.cpp         # Theorem 3.7 Half-A x Half-B factored complementary-wire prover (--sig-file)
    ├── base10_factored_sweep.cpp   # Canonical-ovf-grouped 192-thread factored Base-10 {0,9} prover (p1 <= 16, p2 <= 32)
    ├── stage3_flat128.cpp          # 128-bit flat-hash unfactored cross-check prover
    ├── p2_family_sweep.cpp         # Zero-alloc O(1)-per-layer & O(1)-seam Period-2 solver on b = 24t + 2 <= 100,000
    ├── fermat_bases_test.cpp       # Fermat-base (2^n + 1) prover; rediscovers Seal's 80-digit Base-17 gadget
    ├── base10_p8_p9_sweep.cpp      # Base-10 {0,9} unfactored prover (--shard, --sig-file)
    ├── single_wire_prover.cpp      # Single-wire X(k) = P0 * w0^k * S0 Markov-automaton prover (p <= 16)
    ├── period2_wire_prover.cpp     # Base-10 Myhill-Nerode outer prover for d=1 & d=3 bi-wire tiles (p <= 15)
    ├── gadget_prover.cpp           # General symbolic affine periodic-block prover
    └── symbolic_hunter.cpp         # Trajectory periodic-core skeleton hunter
```

---

## Summary of Main Verified Results

1. **Thirty-Five Verified Lychrel Certificates Across Thirty-Four Bases:**
   - This repository verifies **35** Lychrel certificates in **34** distinct bases (`34` complementary two-wire certificates + `1` single-wire certificate in Base 4) via exact inductive and step-by-step wire-invariance checks in `verify_certificates.py` (alongside classical baselines in `2, 4, 8, 16, 32` by Harborth 1973 and `4, 11, 17, 26` by Seal 1996). The collection includes **25** non-power-of-two bases listed below. Earlier constructions establish existence in **11** of these bases: in October and November 2026, `mizopl` reported `50, 98, 146, 1010, 1106, 1538, 1634, 2234, 2786` and `2906`; Kusayama reported `77` in November; and Ye also gave four-step constructions for five of these bases (`1010, 1106, 1538, 1634` and `2906`) in December. We give explicit certificates for **14** further bases and make no claim of priority:
     - **Known · `mizopl` (Oct 2026):** `50, 98, 146` ([Oct 19, 2026 preprint](https://doi.org/10.5281/zenodo.23468033); [GitHub](https://github.com/mizopl/lychrel-bases-50-98-146-proof)). *(The Oct 19 preprint gave a 92-digit Base-98 example; the Nov 7 manuscript table below includes both 91-digit and 92-digit Base-98 examples.)*
     - **Known · `mizopl` (Nov 2026):** `1010, 1106, 1538, 1634, 2234, 2786, 2906` ([Nov 7 public manuscript proposition](https://github.com/mizopl/lychrel-bases-50-98-146-proof/blob/8480af647fb9343f837a68bb813991c2abdc2543/Lychrel_Bases_JIS.tex#L405-L409), [table](https://github.com/mizopl/lychrel-bases-50-98-146-proof/blob/8480af647fb9343f837a68bb813991c2abdc2543/Lychrel_Bases_JIS.tex#L98-L108), [closure theorem](https://github.com/mizopl/lychrel-bases-50-98-146-proof/blob/8480af647fb9343f837a68bb813991c2abdc2543/Lychrel_Bases_JIS.tex#L141-L171), and [verifier](https://github.com/mizopl/lychrel-bases-50-98-146-proof/blob/8480af647fb9343f837a68bb813991c2abdc2543/verify_lychrel_jis.py#L205-L220) at commit `8480af6`, reproducing all seven $k = 1$ seeds digit-for-digit, including 3,315 digits in Base 2234 and 1,307 digits in Base 2786). Tab Ye also gave four-step constructions in December 2026 for five of these seven bases—[`1010, 1106, 1538, 1634`](https://github.com/TabNahida/LychrelF/blob/45c0a7e1795537237495476398fbc65dc23498c8/docs/discovered-shell-families.md) and [`2906`](https://github.com/TabNahida/LychrelF/blob/45c0a7e1795537237495476398fbc65dc23498c8/docs/base2906-smt-family.md) (counted once among the 11)—along with period-4 [outer](https://github.com/TabNahida/LychrelF/blob/45c0a7e1795537237495476398fbc65dc23498c8/scripts/probe_outer_bases.py) and [core](https://github.com/TabNahida/LychrelF/blob/45c0a7e1795537237495476398fbc65dc23498c8/scripts/search_core_return_bases.py) solvers (noting that [outer-shell tables alone](https://github.com/TabNahida/LychrelF/blob/45c0a7e1795537237495476398fbc65dc23498c8/docs/outer-base-arithmetic.md#L10-L14) still require a matching returning center).
     - **Known · Yuki Kusayama (Nov 2026):** `77` ([Nov 21, 2026 digits](https://github.com/dew-web/lychrel-self-similar/blob/06ca29595f8d6efd0500efc729487cf0bb093c41/families/base77_period6.txt); [Nov 27, 2026 Zenodo archive](https://doi.org/10.5281/zenodo.24581754)).
     - **Verified (14 bases, priority left open):** `3074, 3170, 4154, 4346, 4466, 4706, 6962, 11954, 14690, 15746, 22874, 30866, 47450, 56762` (reaching outer width $m = 2{,}521$ / $5{,}088$-digit seed in Base 4466 and center width $\ell_0 = 1{,}125$ / $2{,}771$-digit seed in Base 56762).
     - **Base 20 (Explicit example · Seal reported existence, 1996):** In Base 20, an explicit $211$-digit seed ($p_1 = p_2 = 8, \Delta = 1, m = 91, \ell_0 = 27$) grows by two digits every eight reverse-and-add steps. Seal reported an example longer than 200 digits in 1996 ([original statement](https://www.mathpages.com/home/dseal.htm); [MathPages `kmath004`](https://www.mathpages.com/home/kmath004.htm)) and omitted its digits; explicit Base-20 examples also appear in Kusayama ([Nov 27, 2026 digits](https://github.com/dew-web/lychrel-self-similar/blob/v2026.11.27/families/base20_period8.txt)) and Isaac Liu ([Dec 11, 2026 Zenodo archive](https://doi.org/10.5281/zenodo.25089638)).
     - These certificates establish existence and give upper bounds for the least starting values in [OEIS A060382](https://oeis.org/A060382). Determining those minima is a separate question.
2. **Five Exact Structural Theorems (Tested in `verify_theorems.py`):**
   - **Theorem 2.1 (Outer-Shell Determinism):** $\mathrm{Det}(G_k(b)) = \frac{b^2 - 1}{2b^2}$ for all $k \ge 2$ (sharp $k=1$ values: $1$ at $b=2$, $1/2$ for $b \ge 3$), tested over finite $(b, k)$ ranges in `verify_theorems.py` and accompanied by `Traps = 0` C++ sweeps across $> 9.37 \times 10^{10}$ states ($G_{18}(2)$, $G_{11}(3)$, $G_6(6)$, $G_5(10)$, $G_5(11)$, $G_4(16)$).
   - **Theorem 3.2 & Corollaries 3.3–3.5 (Carry Conservation, Automatic Non-Palindromicity, & Mod-$(b-1)$ Lifting):** $c_C^{(t)} = 1 - c_R^{(t)}$, $P_t - S_t \equiv 1 \pmod{b-1}$, and $C_t' = 1 - 2P_t \pmod{b-1}$ (checked step-by-step across all 33 two-wire certificates with $b \ge 3$; $b = 2$ skipped).
   - **Theorem 3.7 (Exact Prefix–Suffix Factorization of `OuterAutomaton`):** $\mathcal{R}_u(c_R, \mathrm{ovf}) = \mathcal{A}_u(\mathrm{ovf}) \times \mathcal{B}_u(c_R, \mathrm{ovf})$, reducing seam detection from $O(|\mathcal{A}|\cdot|\mathcal{B}|)$ to $O(|\mathcal{A}| + |\mathcal{B}|)$ hash joins ($> 1{,}000\times$ speedup).
   - **Theorem 4.2 (Lower-Triangular Monodromy & Carry-Template Rigidity):** Unconditional proof that $\ker(\mathcal{L}_{p_1,m,\mathrm{ovf}}) = \{0\}$ for all $(p_1, m, \mathrm{ovf})$ (tested across 456 triples in Python), plus exact $\mathbb{Q}$-nullity $0$ verification across all 34 two-wire certificates.
   - **Theorem 5.3 (Universal Period-2 Wire Collapse):** Modulo $b + 1$, every 2-digit periodic wire tile in *any* base $b \ge 2$ collapses to a single-digit repunit within 2 steps of the first overflow ($\forall p \ge 1$; tested exhaustively across $2 \le b \le 16$ in Python).
3. **Unconditional Base-10 No-Go Bounds (`Open = 0` across all $m, \ell_0 \in [1, \infty)$):**
   - **Complementary $d=1$ wires (`{0, 9}` & `(a, 9-a)`):** Ruled out through **$p_1 = 16$ ($p_2 \le 32$, all $366{,}276{,}479$ canonical signatures, `Open = 0`)**—and for every center period multiple $p = r p_1$ ($r \ge 1$) at $p_1 \in \{2,\dots,10,13,14,15\}$—complementing and extending Hughes's (Dec 2026) Lean-4 $p \le 15$ multi-run bounds; discovers the unique $p_1 = 11, m = 29$ and $p_1 = 12, m = 53$ $\{0, 9\}$ outer shells in $p_1 \le 15$ (whose $m = 53$ outer 17 digits match the 36-step `8^k` autonomous near-miss identically; `verify_theorems.py` checks outer closure for both shells and 11-rotation center impossibility for $p_1 = 11$, while the $p_1 = 12, p_2 = 24$ center refutation is recorded by the C++ sweep in `results/base10_factored_p2_12.log`).
   - **Autonomous $d=1$ single-wires ($5{,}495$ sigs) & arbitrary-center bi-wires ($1{,}694$ sigs):** Ruled out through **$p = 15$** (`Open = 0`; plus $13{,}722 / 13{,}724$ single-wire sigs through $p = 16$).
   - **Period-2 ($d = 2$) wire tiles:** Ruled out for **all $p \in [1, \infty)$**.
   - **Period-3 ($d = 3$) wire tiles:** Ruled out across all **25,896** closed 3-digit walks ($1{,}949$ active signatures) through **$p = 15$** (`Open = 0`).

---

## Quick Verification & Build

```bash
# 1. Verify all 35 Lychrel certificates (<1s) + Theorems 1-5 over exact Q (~8s):
make verify

# 2. Compile all 12 C++20 solvers into bin/:
make all

# 3. Rebuild dist/lychrel-automata-package.tar.gz:
make package
```

## Checksums & Historical OpenTimestamps Archive

- `SHA256SUMS.txt` records current SHA-256 digests for the 31 tracked package files on this branch; the updated `manuscript.pdf` and `SHA256SUMS.txt` on this branch have not been submitted for new blockchain timestamps.
- `archive/ecd5bc7/SHA256SUMS.txt.ots` and `archive/ecd5bc7/paper/manuscript.pdf.ots` preserve the original OpenTimestamps proofs binding `SHA256SUMS.txt` (`c5e41e8a0db796928e797b2b7d351fa7222b927d63c39e6a69940cd1c5b9e703`) and `paper/manuscript.pdf` (`e36100c39399e5256879548c509133197a317d120b3e4c9a830f382b1944f575`) at commit `ecd5bc7269494b1829e4bdfd072d395fe2800880`.

## Citation (Archived `v1.0.0` Release)

The DOI and BibTeX record below identify the **archived `v1.0.0` Zenodo release** (`10.5281/zenodo.25632130`):

```bibtex
@misc{andersen2026lychrel,
  author       = {Andersen, David E.},
  title        = {Width-Independent Markov Automata for Lychrel Gadgets},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.25632130},
  url          = {https://doi.org/10.5281/zenodo.25632130}
}
```
