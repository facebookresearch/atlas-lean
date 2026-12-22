# A unit at positive precision is already a unit one level higher

Let $I$ be an ideal of a commutative ring $R$ with identity and let $n$ be a positive integer. Take $u\in R/I^{n+1}$ and let $\bar u$ denote its image in $R/I^n$. If $\bar u$ is a unit, then $u$ is a unit in $R/I^{n+1}$.

The conclusion concerns the given class one level higher, not a representative in $R$. No locality or completeness assumption on $R$ is required.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [factorPowSucc.isUnit_of_isUnit_image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/PowTransition.lean#L163 "factorPowSucc.isUnit_of_isUnit_image").
