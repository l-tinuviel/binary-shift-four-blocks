# Non-Smooth Four-Block Prime Clusters, Sharp Binary Cut Packing, Bounded-Error Midpoint Prime Pairs, Triangle-Sieve Reductions, and Full-Circle Residual Obstructions for $D = \{2^f - 2^e\}$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/binary-shift-four-blocks/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/binary-shift-four-blocks/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24867179.svg)](https://doi.org/10.5281/zenodo.24867179)

> **Transparency & AI-Assistance Disclosure:** This repository contains an AI-assisted mathematical research draft orchestrated by `l-tinuviel` (outside professional academic mathematics), with analytic sieve derivations, full-circle residual and spectral obstruction analyses, adversarial referee auditing (34 total findings across two audit passes, all addressed prior to v1.0), LaTeX typesetting, Python verification, and Lean 4 formalization generated using large-language-model agents.
>
> **Scope of Machine Verification:** Every theorem in [`lean/BinaryFourBlocks/`](lean/BinaryFourBlocks/) (**54 theorems**, Lean 4.36.0, zero external dependencies) is **unconditionally machine-verified** by the Lean 4 kernel with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** (verified by `AxiomCheck.lean` and GitHub Actions CI with an explicit axiom allowlist and full declaration check). All 9 suites in [`verify_paper_F.py`](verify_paper_F.py) (zero third-party dependencies, resistant to `python -O`) independently verify the exact 10,000-panel directed-integer rational quadrature of $\Omega_1 - \Omega_2 + \Omega_3 < 3.983336 < 3.98335 < 3.99$, exact rational margins ($+50/399$, $+1/8$), binary triangle implication ($L = 2k$, $k=2..7$), sharp $2m$ extremal graphs ($m=1,2$ exhaustive; $m=3$ cut count), exact Table 1 prime-pair counts at $X = 2^{16}, 2^{18}, 2^{20}$, reduced-residue $4$-block admissibility, exact correlated mod-$210$ singular series $s_{210} = 175/72 > 455/192$ and doubling-map kernels $u, u^{(3)} \to -1/2$, certified Table 2 disjoint triangle-and-edge clique covers on $G_{D_k}[\mathcal{R}_4]$ plus the exact $u=5$ modulo-$3$ edge counts and numerical Rayleigh quotient, and (v1.2.0) the Paper G $\mathrm{GEH}[0.998533]$ threshold ($50{,}851.9\times$ Polymath8b), exact rational Gram-matrix PSD verification of fixed-modulus wheel difference measures for odd and even moduli $q \in \{2,4,5,6,7,8,10,11,12,13,15,21,30\}$ (mod $5$ limiting normalized eigenvalue $+3/7$), and zero-float-trust exact integer spectral certificates on $G_{D_k^{(3)}}[\mathcal{R}_5]$ ($2^{16}$ PASS via banded integer Cholesky, $2^{18}$ FAIL via explicit integer cosine witness, $2^{20}$ exact graph/Liouville counts). The standalone certifier [`certify_dk3_cholesky.c`](certify_dk3_cholesky.c) (C99 with GCC/Clang `__int128` extension on 64-bit targets + `libm`) extends the zero-float-trust $128$-bit integer Cholesky and explicit witness certification across all five scales $X = 2^{16}, 2^{18}, 2^{20}, 2^{22}, 2^{24}$ (Table 3) in CI. However, these tools verify the finite algebraic, combinatorial, quadrature, and graph-certificate components only, and do **not** formalize the analytic Bombieri–Vinogradov, convolution Bombieri–Vinogradov, Fourier-inversion, linear/higher-dimensional-sieve, or large-sieve arguments in [`main.pdf`](main.pdf), nor has the manuscript yet undergone human specialist peer review. Independent critique, review, and further formalization are warmly welcomed.

---

## Main Results in [`main.pdf`](main.pdf)

1. **Unconditional Non-Smooth Four-Block Prime-Cluster Theorem (Theorem 1.1):**
   Removes the smoothness assumption $P^+(\Delta) \le \varepsilon\log X$ from Merikoski's $3.99$ Chen-switched weighted prime-pair upper bound (`arXiv:1811.03008` v3) on $J = (X, 3X/2]$ in the unrestricted $W = 1$ setting by splitting collision primes at $y = \exp((\log X)^{1/3})$, deleting $\mathcal{D} = \{p > y : p \mid \Delta\}$ at cost $O_A(X(\log X)^{-A})$, and retaining exact collision Euler products below $y$. Directed-integer $10{,}000$-panel rational quadrature proves $\Omega_1 - \Omega_2 + \Omega_3 < 3.983336 < 3.98335 < 3.99$, yielding a $400$-subblock quadratic lower-bound margin of **$+\frac{50}{399} > 0$** and $\gg_\varepsilon X^{1-\varepsilon}$ integers $n \in (X, 3X/2]$ with primes in $\ge 2$ distinct blocks of any $4$-block partition of size $K_4 = 4m_4$, uniformly in admissible moving tuples $\mathcal{H} \subset [0, X^{1/2}]$.
2. **Sharp Global Binary Cut Packing, Local Three-Cut Theorem, and Almost-Every Cut Ratio (Theorem 1.2):**
   On the literal binary exponent line $\{1, \dots, L\}$ ($L = \lfloor (\log_2 X)/2 \rfloor$, $D_c(X) = \{2^f - 2^e : 1 \le e \le c < f \le L\}$):
   - All failed interior cuts ($m_4 \le c \le L - m_4$) are covered by **at most $2$ clusters** of length $m_4$ (**at most $2m_4$** interior failures, and **at most $3m_4 - 1$** globally on $[1, L - 1]$), with both bounds strictly attained by extremal graphs having the $4$-block property.
   - At every sufficiently large $X$, there exist primes $X \le p < q < 2X$ with **$q - p \in D_{k - m_4}(X) \cup D_k(X) \cup D_{k + m_4}(X)$** (zero additive error; at least one fixed offset $s \in \{-m_4, 0, m_4\}$ succeeds on dyadic scales of upper density $\ge 1/3$).
   - For Lebesgue-almost every fixed cut fraction $t \in (0, 1)$, the failed dyadic scales satisfy $\sum_{N \text{ failed}} 1/N < \infty$ (logarithmic density $1$ success).
3. **Unconditional Bounded-Error Midpoint Prime Pairs, $+43$ Enlargement, and Pointwise $P_2$ (Theorem 1.3):**
   - At the **exact prescribed midpoint** $k = \lfloor L/2 \rfloor$, Hausman–Shapiro's reduced-residue variance bound near $0, 2^k, 2\cdot 2^k, 3\cdot 2^k$ gives primes $p, q \in [X, 2X)$ with **$\operatorname{dist}(q - p, D_k(X)) \le H + 1 = O(K_4 \log K_4)$** (and a one-sided positive even error version).
   - For each fixed eligible $u > 5$ (e.g. $u = 637{,}560$), adding **$43$ shifts** (out of $49$ multiples of $b = 2^{k-5}(2^u - 1)$, with exactly $6$ already in $D_k(X)$) solves the midpoint problem unconditionally for all $X \ge X_0(u)$ via a moving-tuple reduction of Polymath8b's $50$-coordinate sieve.
   - For every prescribed $h \in D_k(X)$, Bienvenu–Shao–Teräväinen (Prop. 6.3) yields $\gg X/(\log X)^2$ primes $p \in [X, 2X)$ with $p + h \in [X, 2X)$ a $X^{1/10}$-rough $P_2$.
4. **Exact Triangle Classification, Clique Number $3$, $\mathrm{GEH}$/Siegel-Zero Reductions, and $\mathrm{EH}$ Three-Block Corollary (Theorem 1.4):**
   - Proves **$a + b \in D_k \iff a = b = 2^f - 2^e$ with $1 \le e \le k - 1$ and $k + 1 \le f \le L - 1$**, so $\operatorname{Cay}(\mathbb{Z}, \pm D_k)$ has clique number **exactly $3$** (no $4$-clique).
   - The explicit moving admissible triple $\{t, t + d, t + 2d\}$ with $d = 3\cdot 2^{k-1} = 2^{k+1} - 2^{k-1} \in D_k(X)$ has pairwise difference prime factors exclusively in $\{2, 3\}$, solving literal $D_k(X)$ under uniform moving-triple **$\mathrm{GEH}[0.998533]$** (via our companion Paper G, [`10.5281/zenodo.24868462`](https://doi.org/10.5281/zenodo.24868462), a **$50{,}851.9\times$** sharpening of Polymath8b's 2014 threshold) and on Siegel-zero windows (Matomäki–Merikoski), while ordinary $\mathrm{EH}[\theta]$ ($\theta > 2/3$) gives a $3$-block $1$-cluster theorem.
5. **Full-Circle Graham–Selberg Residual Identity, Kernel Extremum, Same-Block Reduction, and Spectral/Norm Obstructions (Theorem 1.5):**
   - Proves the exact doubling-map kernel extremum **$\max_{\alpha \in \mathbb{T}} g(\alpha)/K = \frac{1}{2} + O(1/L)$** (ambient Hoffman bound $\frac{1}{3} + O(1/L)$) and correlated Romanoff singular-series limit $s_{\mathrm{full}} \approx 2.5568$ ($s_{210} = \frac{175}{72} > \frac{455}{192}$).
   - Establishes the unconditional full-circle Graham–Selberg residual identity $R(X) = (s_{\mathrm{full}} + o(1))XK + \int_{\mathbb{T}} |E_R|^2 \operatorname{Re} S_{D_k}$ (no major-arc excision) with asymptotic $L^2$-optimality $\min_\lambda \|\Lambda - W_R\|_2^2 = X(\log X - \log R) + o(X\log X)$.
   - Proves the unconditional same-block upper-sieve reduction $\frac{R(X)}{XK} \ge 2 s_{\mathrm{full}} - 4(1 - \theta)\log 2 - M_{\mathrm{same}}(X) + o(1)$, establishing $\int_{\mathbb{T}} |E_R|^2 g = O(XK)$ unconditionally (with no $\log X$ loss) and reducing literal $D_k(X)$ to a same-block upper-sieve factor $< 1.457$ at $\theta = 1/2$.
   - Proves two sharp unconditional obstructions: additive-large-sieve $L^4$ divergence $\int_{\mathbb{T}} |E_R|^4 \gg X^3/(R^2 \log R)$ (ruling out full-circle $L^4$ Cauchy–Schwarz even under GRH), and a modulo-$3$ spectral obstruction $\lambda_{\min}(D^{-1/2} A_{\mathcal{R}_u} D^{-1/2}) \le -\frac{1}{2} - \frac{q_X}{2} + O(1/L)$ on rough-number graphs $G_{D_k}[\mathcal{R}_u]$ ($u > \beta_2 \approx 4.266$). Passing to the **modulo-$3$ filtered subgraph $G_{D_k^{(3)}}[\mathcal{R}_u]$** ($D_k^{(3)} = \{2^f - 2^e \in D_k : f \equiv e \pmod 2\}$) eliminates the mod-$3$ mode ($q_X \equiv 0$), preserves the exact filtered ambient minimum $\min_\alpha u^{(3)}(\alpha) = -1/2 + O(1/L)$ via simultaneous translation $(e, f) \mapsto (e+1, f+1)$, yields a **positive-semidefinite** limiting untwisted difference-measure matrix for **every** fixed modulus $q$ (with exact mod-$5$ limiting normalized nonconstant eigenvalue $+3/7 > 0$), and unconditionally forces $\gg_u X|D_k^{(3)}|/(\log X)^3$ monochromatic edges under every $2$-coloring (including $\Omega$-parity) for $u > \beta_3 \approx 6.6409$ via $3$-dimensional lower-sieve triangles $\{n, n+d, n+2d\}$. Zero-float-trust $128$-bit integer banded Cholesky and explicit integer witness certificates at $u = 5$ establish rigorously that the normalized Hoffman bound beats $P_{\deg}$ at $X = 2^{16}, 2^{20}, 2^{22}$ but **fails** at $X = 2^{18}$ and $X = 2^{24}$ (despite $3{,}445{,}917$ prime–prime edges and Liouville correlation $C_E/E \approx +2.74 \times 10^{-4}$ at $2^{24}$), alongside Python-certified finite-$X$ disjoint triangle-and-edge packings proving $\alpha(G_{D_k}[\mathcal{R}_4]) < |\mathbb{P} \cap [X, 2X)|$ past $C = 2$ (`63,999 < 73,586` at $X = 2^{20}$).

---

## Standalone Zero-`sorry` Lean 4 Library (`lean/BinaryFourBlocks/`, 54 Theorems)

Zero external dependencies (builds in ~3 seconds on Lean `v4.36.0` with zero warnings):

| Module | Theorems | What is Machine-Verified |
|---|---:|---|
| [`SieveAndMargins.lean`](lean/BinaryFourBlocks/SieveAndMargins.lean) | 13 | Chen pointwise switching inequality, Baker–Freiberg $5$-block score & $+1/8$ margin, universal Merikoski subblock score bound $2L_0 v \le L_0(L_0+1) + v(v-1)$, exact $400$-subblock margin $+\frac{50}{399}$, rational combination $< 3.98335 < 3.99$ & $\Omega_3$ log step, universal $4$-block and $5$-block Chebyshev union bounds, discrete BV modulus budget, Polymath8b $\mathrm{GEH}[0.999999972]$ & Paper G $\mathrm{GEH}[0.998533]$ (`> 50,851×`) thresholds, and $\mathrm{EH}$ subdivision arithmetic |
| [`BinaryGeometry.lean`](lean/BinaryFourBlocks/BinaryGeometry.lean) | 20 | Power-of-$2$ order & sum uniqueness, exact midpoint anchors $T, 2T-2, 3T, 4T-2$, admissibility of powers of $2$ at every prime, **universal triangle classification** (`binary_triangle_classification`) & **no $4$-clique** (`binary_no_four_clique`), explicit moving triple $\{0, 3\cdot 2^{k-1}, 6\cdot 2^{k-1}\}$, $+43$-enlargement $6$-hit identity, universal $2$-cluster covering lemma, and arithmetic pigeonhole components for extremal sharpness & dyadic $3$-cut counting |
| [`KernelAndRough.lean`](lean/BinaryFourBlocks/KernelAndRough.lean) | 21 | Exact doubling-map quadratic factorization & quantitative lower bound (`doubling_lower_bound_quantitative`), ambient Hoffman $1/3$ bound, mod-$210$ correlated $s_{210} = 175/72 > 455/192$ & $5 \mid (2^f - 2^e) \implies 3 \mid (2^f - 2^e)$, bilinear residual polarization, pointwise quadratic block majorant, same-block threshold $> 1.457$, clique-cover identity, $X=2^{20}, u=4$ rough packing totals $63{,}999 < 73{,}586$, universal mod-$3$ opposite-residue lemma, rational bound $1257/3257 > 0.3859 > 0.3563$, universal $D_k^{(3)}$ divisibility $3 \mid (2^f - 2^e)$, simultaneous translation doubling (`dk3_simultaneous_shift_doubles`), interior $6 \mid d$ triangle shifts & Boolean $2$-coloring pigeonhole step (`triangle_monochromatic_edge`), integer list sum-of-squares autocorrelation identity (`wheel_difference_correlation_psd`), integer quadratic-form identity & lower bound underlying the mod-$5$ limiting $+3/7$ eigenvalue (`wheel_mod5_limiting_psd_quadratic_form`), mod-$5$ $K_4$ coset completeness, universal Hoffman threshold equivalence, and five literal integer cross-product threshold inequalities (`dk3_certified_five_scales_rational_certs`) |

---

## Quick Verification

```bash
# 1. Run all 9 standalone Python verification suites (resistant to -O, ~6s)
python3 -O verify_paper_F.py

# 2. Run 128-bit exact-integer spectral certification across 2^16..2^24 (~16s; 64-bit GCC/Clang)
gcc -O3 -Wall -Wextra -std=gnu99 certify_dk3_cholesky.c -lm -o certify_dk3_cholesky
./certify_dk3_cholesky

# 3. Build all 54 zero-sorry Lean 4 theorems and audit axioms (~3s)
cd lean
lake build
lake env lean AxiomCheck.lean
```

## Repository Contents

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Complete `amsart` manuscript
- [`verify_paper_F.py`](verify_paper_F.py) — Standalone zero-dependency Python 3 verification suite (9 independent suites, resistant to `python -O`, zero-float quadrature, exact rational wheel Gram-matrix PSD, & exact-integer Cholesky/witness checks)
- [`certify_dk3_cholesky.c`](certify_dk3_cholesky.c) — Standalone 128-bit exact-integer banded Cholesky & witness certifier (C99 + GCC/Clang `__int128` + `libm`) for $G_{D_k^{(3)}}[\mathcal{R}_5]$ across $X = 2^{16}, 2^{18}, 2^{20}, 2^{22}, 2^{24}$
- [`lean/`](lean/) — Standalone Lean 4.36.0 library (`BinaryFourBlocks`, 54 theorems) + `AxiomCheck.lean`
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI running Python (`-O`) + 128-bit C certifier + Lean 4 + allowlist axiom/declaration audit
- [`.zenodo.json`](.zenodo.json) — Zenodo archive metadata
