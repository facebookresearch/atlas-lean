# Flatness of a direct sum is tested on its summands

For any set $I$, take a family $(M_i)_{i\in I}$ of semimodules over a commutative semiring $R$. Flatness over $R$ of the single semimodule $\bigoplus_{i\in I}M_i$ is equivalent to flatness over $R$ of each member of the family.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Lemma (9.6), p. 55, first assertion, for modules over commutative rings with identity; the semiring formulation is not stated there.
- Mathlib: [Module.Flat.directSum_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Basic.lean#L208 "Module.Flat.directSum_iff").
