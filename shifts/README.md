# The nonsquare shift for double factorials

These Lean 4 files accompany Section 6.1 of Draft 20. They use the Lean version and Mathlib revision pinned in the repository's lean/ directory. In a checkout with Elan and the usual C toolchain, run the following from the repository root.

```sh
cd lean
lake exe cache get
sh ../shifts/verify-shift.sh
```

The script builds both files in a temporary directory. The recorded output is in verification.log. Paths and the platform-specific toolchain line may vary.

* ShiftNonsquare.lean proves the parity-sensitive obstruction, constructs a prime witness below 4|A| for nonsquare integers A, and proves x < 8|A| for positive x satisfying x!! + A = y².
* ShiftSearch.lean proves that the finite enumeration contains exactly the integer solutions with positive x and both possible signs of y. Its three examples are for A = 2, −1 and 10.

This supplement covers d = 2 and nonsquare A only. The other results of Section 6 are given as mathematical proofs in the paper. The general positive square shift uses Hotta's Proposition 4.2.

© 2026 Yukun Hu. All rights reserved.
