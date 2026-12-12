# Localization preserves unique factorization of the multiplicative monoid

Let $R$ be a commutative semiring with identity whose multiplicative monoid is a unique factorization monoid. Take any multiplicative submonoid $S\subseteq R$ and any commutative $R$-algebra $A$ realizing the localization at $S$. The multiplicative monoid of $A$ also has unique factorization. The conclusion is a monoid property; it does not assert that $A$ is a nonzero ring.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0AFU](https://stacks.math.columbia.edu/tag/0AFU), Lemma 10.120.7, final assertion, forward direction for integral domains and prime-generated denominator sets. The pinned theorem does not impose either restriction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.of_isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/UniqueFactorization.lean#L79 "UniqueFactorizationMonoid.of_isLocalization").
