# Perfect powers adjacent to double factorials

**Research preprint · Draft 18 · 18 December 2026 · Partial Lean 4 verification**

[中文预稿](prime-cube-18.md) · [Lean 4](#lean-4-verification) · [Finite checks](#reproducing-the-finite-checks)

**研究预稿，尚未同行评审。** Lean 已无条件验证 $1\le x\le256$ 时的全部解，底数和指数均无上限。更大范围已有若干排除和归约。全范围分类仍依赖外部估计和独立的有限计算，尚未完成 Lean 证明。

For positive integers $x$ and integers $y,k \ge 2$, the draft studies

$$
|x!! - y^k| = 1.
$$

The proposed list has four double factorials and five triples. All occur with $x!!+1=y^k$.

| $x$ | $x!!$ | $x!!+1$ |
|---:|---:|---|
| 3 | 3 | $2^2$ |
| 4 | 8 | $3^2$ |
| 5 | 15 | $4^2=2^4$ |
| 6 | 48 | $7^2$ |

**Status.** This is a preliminary, AI-assisted research note. The proof uses the spectral estimates in [Hotta, Propositions 4.2 and 4.3](https://hexagonmath.org/pdf/2612.02559v1). Appendix A compares their parameters with [Tariolle, Proposition 2](https://arxiv.org/html/2612.26449v1). The draft has not undergone independent peer review. The general classification remains open in this Lean project. The two standalone programs check finite claims only.

## Contents

- [Draft in Chinese](prime-cube-18.md). Sections 1–5 cover the double factorial problem. Appendix B separately studies powerful values of sums and differences of two ordinary factorials.
- [Lean project](lean/). The [entry point](lean/DoubleFactorial.lean) imports all modules. The [audit](lean/Audit.lean) prints key theorem statements, hypotheses and axiom dependencies.
- [Python checks](check-prime-cube-18.py). Rational bounds, odd exponents and the two-factorial search.
- [C++ checks](check-double-factorial-18.cpp). Square residues for the odd and even double factorials below the analytic cutoffs.
- [Recorded output](checks/). Both runs of the square search use the same algorithm with different prime moduli.
- [SHA256SUMS](SHA256SUMS). Checksums of the draft, README, Lean sources and configuration, programs and recorded outputs.

## Lean 4 verification

Write $n=\lfloor(x+1)/2\rfloor$ for the number of factors. All theorem names below are relative to the namespace `DoubleFactorial`.

| Result | Scope in this snapshot |
|---|---|
| [`PowerGap.classification_256`](lean/DoubleFactorial/PowerGap256.lean) | Both signs for every $x\le256$ and all $y,k\ge2$. The kernel checks inequalities between consecutive powers. |
| [`PowerGap.classification_iff_above256`](lean/DoubleFactorial/PowerGap256.lean) | The full claim is equivalent to excluding prime exponents for every $x\ge257$. |
| [`minus_square`, `passesEuler_all`](lean/DoubleFactorial/Modulo.lean) | For all $x$, $x!!-1$ cannot equal $y^2$ with $y\ge2$. The Euler filter preserves every solution on the positive side. |
| [`selected_log_bound`](lean/DoubleFactorial/Valuation.lean) | The prime-power argument of §4 implies the prime sum bound (6) given the upper height bound, proved separately in [Height](lean/DoubleFactorial/Height.lean). |
| [`no_large_prime_below_10000`](lean/DoubleFactorial/Consequences.lean) | For $x>256$ and $n<10000$, the primes 3, 5 and 7 exclude all prime exponents $k\ge11$. |
| [`large_square_cutoff`, `high_power_cutoff`](lean/DoubleFactorial/Height.lean) | Conditional on the corresponding spectral inequality and explicit prime-weight estimates. |
| [`cube_cutoff`](lean/DoubleFactorial/Consequences.lean) | Conditional on `CubeTheta` and the finite lower bound at $n=10000$. |

The project defines the unrestricted proposition `Classification` in [Core](lean/DoubleFactorial/Core.lean). The analytic inputs and the remaining finite ranges still need formal proofs. Neither external program supplies a Lean axiom. Appendix B is outside the formalization.

The project pins Lean 4.36.0 and the Mathlib revision. With Elan installed, run these commands from a fresh clone.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

## Reproducing the finite checks

Use Python 3.9 or later with assertions enabled and a C++17 compiler. No additional packages are required.

~~~sh
python3 check-prime-cube-18.py
workdir=$(mktemp -d)
c++ -O3 -std=c++17 check-double-factorial-18.cpp -o "$workdir/check"
"$workdir/check"
"$workdir/check" 200000000
~~~

Each square search should recover $x=4,6$ on the even side and $x=3,5$ on the odd side. The Python checks should end with `All checks passed.` To verify the snapshot on macOS, run `shasum -a 256 -c SHA256SUMS` from the repository root.

