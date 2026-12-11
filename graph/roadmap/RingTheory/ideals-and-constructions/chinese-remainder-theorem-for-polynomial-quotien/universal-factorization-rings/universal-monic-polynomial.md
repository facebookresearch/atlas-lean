# A monic polynomial with independent coefficients

For a commutative ring $R$ with identity and $d\in\mathbb N$, introduce $d$ independent coefficient variables $a_0,\ldots,a_{d-1}$. The generic monic polynomial is the following polynomial in a separate variable $X$:

$$F_d(X)=X^d+\sum_{i=0}^{d-1}a_iX^i\quad\in R[a_0,\ldots,a_{d-1}][X].$$

For $d=0$ the list of variables is empty and $F_0=1$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), first displayed factorization, for generic monic polynomials over the integers with positive factor degrees. Here the lower coefficients are indexed by increasing exponent and the base is arbitrary.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.freeMonic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L45 "Polynomial.freeMonic").
