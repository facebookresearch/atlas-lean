# A surjection cannot increase support dimension

Let $R$ be a commutative ring with identity, and let $f:M\to N$ be a surjective $R$-linear map. Then $\dim_R N\leq\dim_R M$. Neither module needs to be finitely generated. Here dimension counts strict inclusions of prime ideals in the support; the empty support has dimension $-\infty$ and unbounded finite chain lengths give $+\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.27)(1), p. 80, for the inclusion of the quotient’s support into that of the middle module in a short exact sequence. The pinned statement compares the dimensions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim_le_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L72 "Module.supportDim_le_of_surjective").
