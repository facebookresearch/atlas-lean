# A product of two nontrivial semirings is not local

Let $R$ and $S$ be semirings with identity, each with $0\ne1$. Then $R\times S$, with componentwise operations, is not local. Here a semiring is local when $0\ne1$ and in every decomposition $1=x+y$, at least one summand has a two-sided multiplicative inverse. Neither multiplication need be commutative; additive inverses are not assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Chapter 3, Example (3.7), p. 11, for a product of two nonzero commutative rings; the example does not state the theorem for semirings.
- Mathlib uses [IsLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Defs.lean#L28 "IsLocalRing") for the locality condition.
- Mathlib: [IsLocalRing.not_isLocalRing_of_prod_of_nontrivial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/NonLocalRing.lean#L54 "IsLocalRing.not_isLocalRing_of_prod_of_nontrivial").
