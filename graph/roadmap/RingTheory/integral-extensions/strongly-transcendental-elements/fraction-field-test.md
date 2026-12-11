# A fraction-field test for strong transcendence

Let $R\to S\to K$ be a compatible tower of commutative algebras, where $R\to S$ is injective, $K$ is a field, and $K$ is a localization of $S$ at all its non-zero-divisors. An element $x\in S$ is strongly transcendental over $R$ in $S$ if and only if its image in $K$ is transcendental over $R$. On the right, the coefficients of the polynomials tested for vanishing still belong to $R$.

## Sources

- The Stacks Project, *Algebra*, §10.123, [Definition 10.123.7, Tag 00PZ](https://stacks.math.columbia.edu/tag/00PZ), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the paragraph after the definition, for the comparison in fraction fields for an inclusion of domains. There the coefficients are allowed in the fraction field of the base; the pinned conclusion tests over the original base.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsStronglyTranscendental.iff_of_isFractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L109 "IsStronglyTranscendental.iff_of_isFractionRing").
