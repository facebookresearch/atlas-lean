# Module flatness descends along a faithfully flat ring map

Let $R\to S$ be a unital map of commutative rings, and let $M$ be an $R$-module. Assume $S$ is faithfully flat over $R$. If $S\otimes_R M$ is flat **over $S$**, with $S$ acting on the first factor, then $M$ is flat over $R$. There is no finite generation or finite presentation assumption on $M$.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.39.8, Tag 00HJ](https://stacks.math.columbia.edu/tag/00HJ), the implication from flatness of the extended module to flatness over the original ring.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.of_flat_tensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L587 "Module.Flat.of_flat_tensorProduct").
