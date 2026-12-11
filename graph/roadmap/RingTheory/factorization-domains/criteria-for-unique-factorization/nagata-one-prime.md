# Nagata’s one-prime test in a Noetherian domain

Let $R$ be a Noetherian integral domain and $p\in R$ a prime element. If a commutative $R$-algebra $A$ is a localization of $R$ at the powers of $p$, then $R$ is a unique factorization domain if and only if $A$ is a unique factorization domain. The denominator is a prime *element*; the localization here inverts its powers, not all the elements outside the ideal $(p)$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0AFU](https://stacks.math.columbia.edu/tag/0AFU), Lemma 10.120.7, final equivalence, specialized to powers of one prime in a Noetherian domain; [Tag 034R](https://stacks.math.columbia.edu/tag/034R), Lemma 10.120.3, for existence of factorizations under the ascending chain condition on principal ideals.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/UFD.lean#L92 "UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime").
