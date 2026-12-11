# Tensoring with a faithfully flat module detects zero maps

Let $F$ be a faithfully flat module over a commutative ring $R$ with identity. For an $R$-linear map $u:U\to V$, the following are equivalent: $u$ is zero, and the map $F\otimes_R U\to F\otimes_R V$ carrying $y\otimes x$ to $y\otimes u(x)$ is zero. The test concerns the whole map, not the image of one fixed pure tensor.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.39.14(1)–(2), Tag 00HO](https://stacks.math.columbia.edu/tag/00HO), the implication from faithful flatness, with the tensor factors interchanged.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (9.2), p. 54, and (9.5), p. 55, for faithfulness of the tensor functor on morphisms.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FaithfullyFlat.zero_iff_lTensor_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L452 "Module.FaithfullyFlat.zero_iff_lTensor_zero").
