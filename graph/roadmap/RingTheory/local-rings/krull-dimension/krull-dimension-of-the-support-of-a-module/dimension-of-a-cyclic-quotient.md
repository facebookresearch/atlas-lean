# The support dimension of a quotient ring as a module

Let $I$ be any ideal of a commutative ring $R$ with identity. View $R/I$ as an $R$-module by the quotient map. Its support dimension over $R$ equals its Krull dimension as a ring:

$$\dim_R(R/I)=\dim(R/I).$$

One does not have to assume that $I$ is proper; the unit ideal gives an empty support and an empty spectrum, both of dimension $-\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.27)(3), p. 80, for the support description applied to the cyclic module. The comparison of the two dimensions, including the unit ideal, is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim_quotient_eq_ringKrullDim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L63 "Module.supportDim_quotient_eq_ringKrullDim").
