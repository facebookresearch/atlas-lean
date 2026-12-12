# Support under a surjective module map

If $v:M\to Q$ is a surjection of modules over a commutative ring $R$ with identity, then

$$
\operatorname{Supp}_R(Q)\subseteq\operatorname{Supp}_R(M).
$$

Thus $Q_P\ne 0$ implies $M_P\ne 0$ for every prime $P$ of $R$, with no restriction on the number of generators.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00L3](https://stacks.math.columbia.edu/tag/00L3), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.40.9(3), formulated for a quotient module; the declaration uses a surjective linear map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.support_subset_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L163 "Module.support_subset_of_surjective").
