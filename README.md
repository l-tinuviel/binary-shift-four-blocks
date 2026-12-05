# Non-Smooth Four-Block Prime Clusters, Sharp Binary Cut Packing, Bounded-Error Midpoint Prime Pairs, and Triangle-Sieve Reductions for $D = \{2^f - 2^e\}$

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/binary-shift-four-blocks/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/binary-shift-four-blocks/actions/workflows/verify.yml)

> **Transparency & AI-Assistance Disclosure:** This repository contains an AI-assisted mathematical research draft orchestrated by `l-tinuviel` (outside professional academic mathematics), with analytic sieve derivations, adversarial referee auditing (19 findings addressed prior to release), LaTeX typesetting, Python verification, and Lean 4 formalization generated using large-language-model agents.
>
> **Scope of Machine Verification:** Every theorem in [`lean/BinaryFourBlocks/`](lean/BinaryFourBlocks/) (**32 theorems**, Lean 4.36.0, zero external dependencies) is **unconditionally machine-verified** by the Lean 4 kernel with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** (verified by `AxiomCheck.lean` and GitHub Actions CI), and all 6 suites in [`verify_paper_F.py`](verify_paper_F.py) independently verify the exact 10,000-panel directed-integer rational quadrature of $\Omega_1 - \Omega_2 + \Omega_3 < 3.983336 < 3.98335 < 3.99$, exact rational margins ($+50/399$, $+1/8$), binary triangle classification, sharp $2m$ extremal graphs ($m=1,2$ exhaustive; $m=3$ cut count), exact Table 1 prime counts at $X = 2^{16}, 2^{18}, 2^{20}$, and reduced-residue $4$-block admissibility using only the Python 3 standard library. However, these scripts verify the finite algebraic, combinatorial, and quadrature components only, and do **not** formalize the analytic Bombieri–Vinogradov, convolution Bombieri–Vinogradov, Fourier-inversion, or linear-sieve arguments in [`main.pdf`](main.pdf), nor has the manuscript yet undergone human specialist peer review. Independent critique, review, and further formalization are warmly welcomed.

---

## Main Results in [`main.pdf`](main.pdf)

1. **Unconditional Non-Smooth Four-Block Prime-Cluster Theorem (Theorem 1.1):**
   Removes the smoothness assumption $P^+(\Delta) \le \varepsilon\log X$ from Merikoski's $3.99$ Chen-switched weighted prime-pair upper bound (`arXiv:1811.03008` v3) on $J = (X, 3X/2]$ in the unrestricted $W = 1$ setting by splitting collision primes at $y = \exp((\log X)^{1/3})$, deleting $\mathcal{D} = \{p > y : p \mid \Delta\}$ at cost $O_A(X(\log X)^{-A})$, and retaining exact collision Euler products below $y$. Directed-integer $10{,}000$-panel rational quadrature proves $\Omega_1 - \Omega_2 + \Omega_3 < 3.983336 < 3.98335 < 3.99$, yielding a $400$-subblock quadratic lower-bound margin of **$+\frac{50}{399} > 0$** and $\gg_\varepsilon X^{1-\varepsilon}$ integers $n \in (X, 3X/2]$ with primes in $\ge 2$ distinct blocks of any $4$-block partition of size $K_4 = 4m_4$, uniformly in admissible moving tuples $\mathcal{H} \subset [0, X^{1/2}]$.
2. **Sharp Global Binary Cut Packing & Local Midpoint Three-Cut Theorem (Theorem 1.2):**
   On the literal binary exponent line $\{1, \dots, L\}$ ($L = \lfloor (\log_2 X)/2 \rfloor$, $D_c(X) = \{2^f - 2^e : 1 \le e \le c < f \le L\}$):
   - All failed interior cuts ($m_4 \le c \le L - m_4$) are covered by **at most $2$ clusters** of length $m_4$ (**at most $2m_4$** interior failures, and **at most $3m_4 - 1$** globally on $[1, L - 1]$), with both bounds strictly attained by extremal graphs having the $4$-block property.
   - At every sufficiently large $X$, there exist primes $X \le p < q < 2X$ with **$q - p \in D_{k - m_4}(X) \cup D_k(X) \cup D_{k + m_4}(X)$** (zero additive error; at least one fixed offset $s \in \{-m_4, 0, m_4\}$ succeeds on dyadic scales of upper density $\ge 1/3$).
3. **Unconditional Bounded-Error Midpoint Prime Pairs, $+43$ Enlargement, and Pointwise $P_2$ (Theorem 1.3):**
   - At the **exact prescribed midpoint** $k = \lfloor L/2 \rfloor$, Hausman–Shapiro's reduced-residue variance bound near $0, 2^k, 2\cdot 2^k, 3\cdot 2^k$ gives primes $p, q \in [X, 2X)$ with **$\operatorname{dist}(q - p, D_k(X)) \le H + 1 = O(K_4 \log K_4)$** (and a one-sided positive even error version).
   - For each fixed eligible $u > 5$ (e.g. $u = 637{,}560$), adding **$43$ shifts** (out of $49$ multiples of $b = 2^{k-5}(2^u - 1)$, with exactly $6$ already in $D_k(X)$) solves the midpoint problem unconditionally for all $X \ge X_0(u)$ via a moving-tuple reduction of Polymath8b's $50$-coordinate sieve.
   - For every prescribed $h \in D_k(X)$, Bienvenu–Shao–Teräväinen (Prop. 6.3) yields $\gg X/(\log X)^2$ primes $p \in [X, 2X)$ with $p + h \in [X, 2X)$ a $X^{1/10}$-rough $P_2$.
4. **Exact Triangle Classification, Clique Number $3$, $\mathrm{GEH}$/Siegel-Zero Reductions, and $\mathrm{EH}$ Three-Block Corollary (Theorem 1.4):**
   - Proves **$a + b \in D_k \iff a = b = 2^f - 2^e$ with $1 \le e \le k - 1$ and $k + 1 \le f \le L - 1$**, so $\operatorname{Cay}(\mathbb{Z}, \pm D_k)$ has clique number **exactly $3$** (no $4$-clique).
   - The explicit moving admissible triple $\{t, t + d, t + 2d\}$ with $d = 3\cdot 2^{k-1} = 2^{k+1} - 2^{k-1} \in D_k(X)$ has pairwise difference prime factors exclusively in $\{2, 3\}$, solving literal $D_k(X)$ under uniform moving-triple $\mathrm{GEH}[0.999999972]$ (Polymath8b) and on Siegel-zero windows (Matomäki–Merikoski), while ordinary $\mathrm{EH}[\theta]$ ($\theta > 2/3$) gives a $3$-block $1$-cluster theorem.

---

## Standalone Zero-`sorry` Lean 4 Library (`lean/BinaryFourBlocks/`, 32 Theorems)

Zero external dependencies (builds in ~3 seconds on Lean `v4.36.0` with zero warnings):

| Module | Theorems | What is Machine-Verified |
|---|---:|---|
| [`SieveAndMargins.lean`](lean/BinaryFourBlocks/SieveAndMargins.lean) | 12 | Chen pointwise switching inequality, Baker–Freiberg $5$-block score & $+1/8$ margin, universal Merikoski subblock score bound $2L_0 v \le L_0(L_0+1) + v(v-1)$, exact $400$-subblock margin $+\frac{50}{399}$, rational combination $< 3.98335 < 3.99$ & $\Omega_3$ log step, universal $4$-block and $5$-block Chebyshev union bounds, discrete BV modulus budget, Polymath8b $\mathrm{GEH}[0.999999972]$ threshold, and $\mathrm{EH}$ subdivision arithmetic |
| [`BinaryGeometry.lean`](lean/BinaryFourBlocks/BinaryGeometry.lean) | 20 | Power-of-$2$ order & sum uniqueness, exact midpoint anchors $T, 2T-2, 3T, 4T-2$, admissibility of powers of $2$ at every prime, **universal triangle classification** (`binary_triangle_classification`) & **no $4$-clique** (`binary_no_four_clique`), explicit moving triple $\{0, 3\cdot 2^{k-1}, 6\cdot 2^{k-1}\}$, $+43$-enlargement $6$-hit identity, universal $2$-cluster covering lemma, and arithmetic pigeonhole components for extremal sharpness & dyadic $3$-cut counting |

---

## Quick Verification

```bash
# 1. Run all 6 standalone Python verification suites (~2s)
python3 verify_paper_F.py

# 2. Build all 32 zero-sorry Lean 4 theorems and audit axioms (~3s)
cd lean
lake build
lake env lean AxiomCheck.lean
```

## Repository Contents

- [`main.tex`](main.tex) / [`main.pdf`](main.pdf) — Complete `amsart` manuscript (all 19 automated hostile-referee findings addressed)
- [`verify_paper_F.py`](verify_paper_F.py) — Standalone zero-dependency Python 3 verification suite (6 independent suites, zero-float 10,000-panel quadrature)
- [`lean/`](lean/) — Standalone Lean 4.36.0 library (`BinaryFourBlocks`) + `AxiomCheck.lean`
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI running Python + Lean 4 + axiom/sorry audit
- [`.zenodo.json`](.zenodo.json) — Zenodo archive metadata
