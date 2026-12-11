# Units of the power series ring

Let $A$ be a ring with identity, not necessarily commutative, and let $f=\sum_{i\geq 0}a_i X^i\in A[[X]]$, where $X$ commutes with the coefficients. Then $f$ has a two-sided multiplicative inverse in $A[[X]]$ exactly when $a_0$ has a two-sided multiplicative inverse in $A$.

## Sources

- R. Gardner, [*Rings of Polynomials and Formal Power Series*](https://faculty.etsu.edu/gardnerr/5410/notes/III-5.pdf), notes for §III.5, revision of 24 April 2024, Proposition III.5.9(i), p. 9.
- V. Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §16.8.1, Theorem 16.27, p. 447, for commutative coefficient rings.
- Pinned Mathlib: [PowerSeries.isUnit_iff_constantCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Inverse.lean#L91 "PowerSeries.isUnit_iff_constantCoeff"), for unital coefficient rings.
