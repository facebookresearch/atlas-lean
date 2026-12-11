# The scalar-extension map into a faithfully flat tensor product is injective

Let $R\to S$ be a unital homomorphism of commutative rings for which $S$ is faithfully flat as an $R$-module. For every $R$-module $M$, the $R$-linear map

$$
M\longrightarrow S\otimes_R M,\qquad m\longmapsto 1_S\otimes m,
$$

is injective. No generation hypothesis on $M$ is needed.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.82.15, Tag 05CK](https://stacks.math.columbia.edu/tag/05CK), universal injectivity and the explicit map in the proof.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.15)(1)–(2), p. 56, and solution, p. 190, with the algebra factor written on the left here.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FaithfullyFlat.tensorProduct_mk_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Algebra.lean#L91 "Module.FaithfullyFlat.tensorProduct_mk_injective").
