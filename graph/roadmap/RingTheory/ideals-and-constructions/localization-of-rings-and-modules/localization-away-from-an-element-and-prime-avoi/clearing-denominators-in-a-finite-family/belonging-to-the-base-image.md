# Belonging to the image of the base semiring

Let $S$ be a commutative algebra over a commutative semiring $R$, both with identity, and write $\ell:R\to S$ for the structure map. An element $x\in S$ belongs to the **base image** if there exists $a\in R$ with $\ell(a)=x$. This is the meaning of an “integer” in the language of clearing denominators. It is a membership condition in $\ell(R)$, not the condition of satisfying a monic polynomial over $R$. The definition does not require $S$ to be a localization or $\ell$ to be injective.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (11.1), p. 66, for the map from a commutative ring to its localization, taking a base element to a fraction with denominator one. The predicate on an arbitrary commutative semiring algebra is the pinned definition.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.IsInteger](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L47 "IsLocalization.IsInteger").
