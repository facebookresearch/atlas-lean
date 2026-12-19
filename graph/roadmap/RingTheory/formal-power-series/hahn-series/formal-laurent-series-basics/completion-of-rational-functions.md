# Completing the rational function field at the variable

Let $k$ be a field. Complete $k(X)$ for its discrete $X$-adic valuation, the one corresponding to the prime $(X)$ of $k[X]$. There is a ring isomorphism

$$
\widehat{k(X)}_{\,(X)}\;\cong\; k((X)).
$$

Here the completion is of the valued field, not a quotient by powers of an ideal of $k(X)$.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), PDF of 23 September 2026, Theorem 2.1 and Example 2.2, p. 20, for completion at the valuation defined by the variable; the credited declaration is a ring equivalence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.ratfuncAdicComplRingEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L1032 "LaurentSeries.ratfuncAdicComplRingEquiv").
