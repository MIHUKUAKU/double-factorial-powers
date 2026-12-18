# Perfect powers adjacent to double factorials

**Research draft 18 · 18 December 2026**  
[中文研究稿](prime-cube-18.md) · [Finite checks](#reproducing-the-finite-checks)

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

**Status.** This is a preliminary, AI-assisted research note. The proof uses the spectral estimates in [Hotta, Propositions 4.2 and 4.3](https://hexagonmath.org/pdf/2612.02559v1). Appendix A compares their parameters with [Tariolle, Proposition 2](https://arxiv.org/html/2612.26449v1). The draft has not been independently peer reviewed or formalized in Lean. The computations check finite claims only.

## Contents

- [Draft in Chinese](prime-cube-18.md). Sections 1–5 cover the double factorial problem. Appendix B separately studies powerful values of sums and differences of two ordinary factorials.
- [Python checks](check-prime-cube-18.py). Rational bounds, odd exponents and the two-factorial search.
- [C++ checks](check-double-factorial-18.cpp). Square residues for the odd and even double factorials below the analytic cutoffs.
- [Recorded output](checks/). Both runs of the square search use the same algorithm with different prime moduli.
- [SHA256SUMS](SHA256SUMS). Checksums of the note, programs, README and outputs in this snapshot.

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

