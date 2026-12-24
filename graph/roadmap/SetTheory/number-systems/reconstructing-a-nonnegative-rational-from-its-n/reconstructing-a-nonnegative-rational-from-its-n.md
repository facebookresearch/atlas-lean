# Reconstructing a nonnegative rational from its natural numerator and denominator

For a nonnegative rational number $q$, forming the nonnegative fraction from its natural numerator and its positive natural denominator recovers $q$. The constructor interprets denominator zero as zero, but the denominator extracted from $q$ is never zero. The reduced representation of zero has numerator zero and denominator one.

## Sources

- Mathlib, [`NNRat.num_divNat_den`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/NNRat/Defs.lean#L381 "NNRat.num_divNat_den").
