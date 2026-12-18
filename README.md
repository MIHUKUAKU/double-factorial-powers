# Perfect powers adjacent to double factorials

**Yukun Hu · Research preprint · Draft 20 · 18 December 2026**

[Draft 20 on Zenodo](https://doi.org/10.5281/zenodo.25380849) · [Draft 18](https://doi.org/10.5281/zenodo.25378090) · [Lean theorem](lean/DoubleFactorial/Classification.lean) · [Axiom report](checks/lean-audit.txt)

[第 20 稿 PDF](Perfect-Powers-Adjacent-to-Double-Factorials-v20.pdf) · [中文全文](prime-cube-20.md) · [LaTeX](Perfect-Powers-Adjacent-to-Double-Factorials-v20.tex) · [Lean 4](#lean-4-verification) · [Finite checks](#reproducing-the-finite-checks)

**本文的三项主要贡献** 是奇双阶乘的分层计费、奇素数次幂的单位群论证，以及多阶乘方程 $F_d(x)+A=y^2$ 的一般有限性定理。第 6 节对每个固定正步长和整数平移给出显式上界，正平方平移使用 Hotta 命题 4.2。

**Contributions**

1. Counting odd multiples at each valuation level sharpens the weight bound for odd double factorials. This proves completeness of the four square indices tabulated by Ulas (2012, Table 3) under the stated estimates.
2. A unit-group argument retains full prime-power divisibility and treats both signs and both parities in the exclusion of odd prime exponents.
3. For multifactorials of any fixed positive step, Section 6 gives effective bounds for every fixed integer shift. The positive square case uses Hotta’s Proposition 4.2 and yields matching orders of growth for the largest admissible index.

**研究预稿，尚未同行评审。** Lean 4 已在四项显式外部估计的前提下证明全部正整数范围内恰有五组解。工程已完成全部有限排除，其中部分使用 `native_decide`。四项外部估计本身尚未在本工程内证明。

For positive integers $x$ and integers $y,k \ge 2$, the draft studies

$$
|x!! - y^k| = 1.
$$

Under the four estimates stated below, there are four double factorials and five triples. All occur with $x!!+1=y^k$.

| $x$ | $x!!$ | $x!!+1$ |
|---:|---:|---|
| 3 | 3 | $2^2$ |
| 4 | 8 | $3^2$ |
| 5 | 15 | $4^2=2^4$ |
| 6 | 48 | $7^2$ |

**Status.** This is a preliminary, AI-assisted research note. The proof uses the spectral estimates in [Hotta, Propositions 4.2 and 4.3](https://hexagonmath.org/pdf/2612.02559v1). Appendix A compares their parameters with [Tariolle, Proposition 2](https://arxiv.org/html/2612.26449v1). The draft has not undergone independent peer review. Lean proves the full implication from four stated hypotheses to the five-triple classification. The Python and C++ programs reproduce finite checks independently.

## Changes in Draft 20

Let $F_d(x)$ denote the product of all positive terms in $x,x-d,x-2d,\ldots$. Theorem 2 gives bounds on $x$ in $F_d(x)+A=y^2$ for every fixed $d\ge1$ and $A\in\mathbb Z$. For $A=a^2$ with $1\le a\le H$, the largest index has order $\log H/\log\log H$ for fixed $d$, using Hotta’s balanced-factor estimate. The nonsquare and zero cases do not require this estimate.

The main classification retains the [verification snapshot](https://github.com/MIHUKUAKU/double-factorial-powers/tree/5354fdcdd2bb865a033384e2256e09d1847a029c). A [separate Lean supplement](shifts/) verifies Section 6.1 for $d=2$ and nonsquare $A$. The rest of Section 6 is proved in the paper. Earlier versions include [Draft 19 on GitHub](https://github.com/MIHUKUAKU/double-factorial-powers/tree/d42b70041d16b13fb7f02da621f4de89da5cff18) and [Draft 18 on Zenodo](https://doi.org/10.5281/zenodo.25378090).

## Contents

- [Draft 20 in Chinese](prime-cube-20.md). Sections 1–5 cover the double factorial problem. Section 6 proves effective bounds for multifactorials. Appendix B separately studies powerful values of sums and differences of two ordinary factorials.
- [Lean project](lean/). The [entry point](lean/DoubleFactorial.lean) imports the classification theorem. The [audit](lean/Audit.lean) prints key theorem statements, hypotheses and axiom dependencies.
- [Python checks](check-prime-cube-18.py). Rational bounds, odd exponents and the two-factorial search.
- [C++ checks](check-double-factorial-18.cpp). Square residues for the odd and even double factorials below the analytic cutoffs.
- [Recorded output](checks/). Both runs of the square search use the same algorithm with different prime moduli.
- [SHA256SUMS](SHA256SUMS). Checksums of the draft, README, Lean sources and configuration, programs and recorded outputs.

## Lean 4 verification

The main theorem [`DoubleFactorial.classification_relative`](lean/DoubleFactorial/Classification.lean) covers both signs, all $x\ge 1$ and all $y,k\ge 2$. Its conclusion [`Classification`](lean/DoubleFactorial/Core.lean) is an equivalence with the five triples above. It has four explicit hypotheses.

| Lean hypothesis | Mathematical input |
|---|---|
| [`Layers.RS`](lean/DoubleFactorial/OddLayers.lean) | Upper and lower bounds on the Chebyshev function from Rosser and Schoenfeld, reference [5] in the draft |
| [`RR`](lean/DoubleFactorial/Progression.lean) | Lower estimates for primes congruent to 2 modulo 3 from Ramaré and Rumely [6] |
| [`SquareSpectral (Hotta.W Hotta.E)`](lean/DoubleFactorial/Height.lean) | The balanced-factor specialization of Hotta [4], Proposition 4.2 |
| [`PowerSpectral (Hotta.W Hotta.V)`](lean/DoubleFactorial/Height.lean) | The adjacent high-power specialization of Hotta [4], Proposition 4.3 |

The project proves the implications from these estimates. It does not derive the four inputs from first principles. The auxiliary `Ordered` estimate in [HottaBridge](lean/DoubleFactorial/HottaBridge.lean) is absent from the main theorem's assumptions. The distance-zero remark and Appendix B are outside its scope.

**Finite computations.** [PowerGap256](lean/DoubleFactorial/PowerGap256.lean) verifies $x\le256$ in the kernel. [FiniteRange](lean/DoubleFactorial/FiniteRange.lean) extends this to $x\le19998$ without analytic hypotheses. [PrimeWeights](lean/DoubleFactorial/PrimeWeights.lean) supplies the numerical lower bounds for the cubic and higher-power arguments. [OddWalk](lean/OddWalk.lean) computes residues up to 99,999,999 odd factors, with the filter justified in [WalkProof](lean/DoubleFactorial/WalkProof.lean). No result from the Python or C++ programs is imported into Lean.

**Trust boundary.** The [audit output](checks/lean-audit.txt) lists the three standard Lean axioms and 14 dependencies generated by `native_decide` for the final theorem. These checks trust native compilation. No `sorryAx` occurs. The four mathematical assumptions appear in the theorem type, separately from the axiom report.

The project pins Lean 4.36.0 and the Mathlib revision. With Elan installed, run these commands from a fresh clone. The native checks require a working C toolchain and may take several minutes.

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

© 2026 Yukun Hu. All rights reserved. The preprint and accompanying code are publicly readable.
