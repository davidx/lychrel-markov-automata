# Width-Independent Markov Automata for Lychrel Gadgets

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25632130.svg)](https://doi.org/10.5281/zenodo.25632130)

**Author:** David E. Andersen  
**Repository:** `https://github.com/davidx/lychrel-markov-automata`  
**DOI:** [10.5281/zenodo.25632130](https://doi.org/10.5281/zenodo.25632130)

Self-contained research manuscript, formal verification suite, and portable C++20 compute package for **Lychrel gadgets** across positional bases $b \ge 2$—including **Base 10 (the 196 Problem)**.

Zero external libraries are required: every C++ solver compiles with standard `g++` or `clang++` (`-std=c++20 -O3 -pthread`), and both formal verifiers use only the Python 3 standard library (`fractions.Fraction` and exact arbitrary-precision integers).

---

## Package Layout

```text
.
├── LICENSE                         # MIT open-source license
├── Makefile                        # Portable macOS (arm64/x86_64) & Linux (x86_64/aarch64) build + verification targets
├── README.md                       # Master package guide & reproduction runbook
├── SHA256SUMS.txt                  # Deterministic SHA-256 manifest for archival & blockchain timestamping
├── SHA256SUMS.txt.ots              # OpenTimestamps Bitcoin-anchored proof for SHA256SUMS.txt
├── verify_certificates.py          # Standalone inductive + wire-invariance verifier for all 35 gadget certificates (<1.0s)
├── verify_theorems.py              # Exact Q-arithmetic / algebraic verifier for Paper Theorems 1-5 (~8s)
├── data/
│   └── certificates_extended.json  # Machine-readable digit certificates for bases 1538..56762
├── paper/
│   ├── manuscript.tex              # Publication-grade amsart LaTeX manuscript (complete proofs & tables)
│   ├── manuscript.pdf              # Compiled publication PDF
│   └── manuscript.pdf.ots          # OpenTimestamps Bitcoin-anchored proof for manuscript.pdf
├── results/                        # Full verification & 192-vCPU sweep logs reproducing Tables 1-4
├── scripts/
│   └── run_cloud_sweeps.sh         # Turnkey Linux/macOS cloud CPU launcher
└── src/
    ├── outer_shell.cpp             # Exact 1-bit outer-shell graph G_k(b) analyzer (Det(b) & Traps = 0 up to 34.4B states)
    ├── dual_automaton_prover.cpp   # Decoupled width-independent OuterAutomaton + CenterAutomaton solver
    ├── factored_stage3.cpp         # Theorem 3.7 Half-A x Half-B factored complementary-wire prover (recovers Base 20)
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

1. **Twenty-Five Post-1996 Non-Power-of-2 Lychrel Bases (22 Newly Proved + 3 Independently Confirmed) & Seal's Lost 1996 Base-20 Certificate:**
   - All **35** certificates (`34` two-wire + `1` Base-4 single-wire) pass exact inductive and step-by-step wire-invariance verification in `verify_certificates.py`:
     - **Recovered Seal 1996 Base-20 certificate:** explicit $211$-digit certificate ($p_1 = p_2 = 8, \Delta = 1, m = 91, \ell_0 = 27$) recovered and proved unique across all $11{,}495$ canonical $\{0,19\}$ signatures for $2 \le p_1 \le 8$ ($0$ solutions for $p_1 \le 7$; also independently recovered in Oct 2026 by Kusayama and `taco-jpg`).
     - **Independently confirmed Oct 2026 bases (`mizopl` et al., `github.com/mizopl/lychrel-bases-50-98-146-proof`, Zenodo `10.5281/zenodo.23468033`):** `50, 98, 146` (our Base-98 seed, $\ell_0 = 15$, $91$ digits, is $1$ digit shorter than mizopl's $\ell_0 = 16$, $92$-digit seed).
     - **22 Newly Proved Bases ($b \le 100{,}000$):** **`77, 1010, 1106, 1538, 1634, 2234, 2786, 2906, 3074, 3170, 4154, 4346, 4466, 4706, 6962, 11954, 14690, 15746, 22874, 30866, 47450, 56762`** (reaching $m = 2{,}521$ / $5{,}088$-digit seed in Base 4466 and $\ell_0 = 1{,}125$ in Base 56762).
2. **Five Exact Structural Theorems (Verified in `verify_theorems.py`):**
   - **Theorem 2.1 (Outer-Shell Determinism):** $\mathrm{Det}(G_k(b)) = \frac{b^2 - 1}{2b^2}$ for all $k \ge 2$ (sharp $k=1$ values: $1$ at $b=2$, $1/2$ for $b \ge 3$), with `Traps = 0` across $> 9.37 \times 10^{10}$ states ($G_{18}(2)$, $G_{11}(3)$, $G_6(6)$, $G_5(10)$, $G_5(11)$, $G_4(16)$).
   - **Theorem 3.2 & Corollaries 3.3–3.5 (Carry Conservation, Automatic Non-Palindromicity, & Mod-$(b-1)$ Lifting):** $c_C^{(t)} = 1 - c_R^{(t)}$, $P_t - S_t \equiv 1 \pmod{b-1}$, and $C_t' = 1 - 2P_t \pmod{b-1}$.
   - **Theorem 3.7 (Exact Prefix–Suffix Factorization of `OuterAutomaton`):** $\mathcal{R}_u(c_R, \mathrm{ovf}) = \mathcal{A}_u(\mathrm{ovf}) \times \mathcal{B}_u(c_R, \mathrm{ovf})$, reducing seam detection from $O(|\mathcal{A}|\cdot|\mathcal{B}|)$ to $O(|\mathcal{A}| + |\mathcal{B}|)$ hash joins ($> 1{,}000\times$ speedup).
   - **Theorem 4.2 (Lower-Triangular Monodromy & Carry-Template Rigidity):** Unconditional proof that $\ker(\mathcal{L}_{p_1,m,\mathrm{ovf}}) = \{0\}$ for all $(p_1, m, \mathrm{ovf})$, plus exact $\mathbb{Q}$-nullity $0$ verification across all 34 two-wire certificates.
   - **Theorem 5.3 (Universal Period-2 Wire Collapse):** Modulo $b + 1$, every 2-digit periodic wire tile in *any* base $b \ge 2$ collapses to a single-digit repunit within 2 steps of the first overflow ($\forall p \ge 1$).
3. **Unconditional Base-10 No-Go Bounds (`Open = 0` across all $m, \ell_0 \in [1, \infty)$):**
   - **Complementary $d=1$ wires (`{0, 9}` & `(a, 9-a)`):** Ruled out through **$p_1 = 16$ ($p_2 \le 32$, all $366{,}276{,}479$ canonical signatures, `Open = 0`)**—and for every center period multiple $p = r p_1$ ($r \ge 1$) at $p_1 \in \{2,\dots,10,13,14,15\}$—complementing and extending Hughes's (Dec 2026) Lean-4 $p \le 15$ multi-run bounds; discovers and center-refutes the unique $p_1 = 11, m = 29$ and $p_1 = 12, m = 53$ $\{0, 9\}$ outer shells in $p_1 \le 15$ (whose $m = 53$ outer 17 digits match the 36-step `8^k` autonomous near-miss identically).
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

## Citation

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
