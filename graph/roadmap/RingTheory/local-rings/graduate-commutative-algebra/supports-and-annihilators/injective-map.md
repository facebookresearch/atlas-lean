# Support under an injective module map

Suppose $u:L\to M$ is an injective linear map over a commutative ring $R$ with identity. Every prime at which $L$ has nonzero localization is also a prime at which $M$ has nonzero localization:

$$
\operatorname{Supp}_R(L)\subseteq\operatorname{Supp}_R(M).
$$

Neither module needs to be finitely generated.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00L3](https://stacks.math.columbia.edu/tag/00L3), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.40.9(2), formulated for a submodule inclusion; the declaration accepts any injective linear map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.support_subset_of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L156 "Module.support_subset_of_injective").
