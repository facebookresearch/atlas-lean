# Maximal chains from weak covering steps

Let $P$ be a partially ordered set with a least and a greatest element, and let $n$ be a natural number. Take a tuple $x_0,\ldots,x_n$ in $P$ from the least element to the greatest. Suppose that at each step $x_i\le x_{i+1}$ with no point strictly between them. The set of tuple values is a maximal chain: its points are pairwise comparable and it is contained in no strictly larger such set.

## Sources

- Mathlib, [`IsMaxChain.range_fin_of_covBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/FlagRange.lean#L37 "IsMaxChain.range_fin_of_covBy").
