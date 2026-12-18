# The coefficient selected by the order of a Hahn series

Let $\Gamma$ be a partially ordered set and $R$ a set with a distinguished zero. For a Hahn series $x$, its support $S$ consists of the exponents whose coefficients in $R$ are nonzero. Every infinite sequence in $S$ has a pair of positions $i<j$ with the earlier exponent less than or equal to the later one.

For nonzero $x$, let $g$ be the minimal exponent chosen by its extended order. The leading coefficient of $x$ is the coefficient $x_g$ at this same choice, not a second choice of minimal exponent. The zero series has leading coefficient $0\in R$.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definitions 2.2.1 and 2.2.3, p. 7, for the coefficients and least exponent of a nonzero Hahn series in the field setting. The definition of the coefficient selected in a partial order, including the zero convention, is the pinned one.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.leadingCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L328 "HahnSeries.leadingCoeff").
