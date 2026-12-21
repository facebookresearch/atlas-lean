# Flatness over a localization and over the original semiring

Let $R$ be a commutative semiring, $S$ a multiplicative submonoid, and $A$ any commutative $R$-algebra realizing the localization at $S$. Let $M$ be an $A$-semimodule with a compatible $R$-action: restricting the action through $R\to A$ gives the specified scalars on $M$. Then $M$ is flat over $A$ if and only if $M$ is flat over $R$. No finiteness condition on $M$ is required.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HT](https://stacks.math.columbia.edu/tag/00HT), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, part (2), for modules over commutative rings. The pinned equivalence permits semirings and any model of the localization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.flat_iff_of_isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Localization.lean#L52 "Module.flat_iff_of_isLocalization").
