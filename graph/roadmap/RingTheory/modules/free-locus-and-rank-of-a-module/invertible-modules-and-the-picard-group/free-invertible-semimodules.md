# Freeness of an invertible semimodule is equivalent to an isomorphism with the base

Let $R$ be a commutative semiring with identity. For an invertible $R$-semimodule $L$, the following are equivalent: $L$ is free over $R$, and there exists an $R$-linear isomorphism $L\simeq R$. The right side asks for existence of an isomorphism with the regular semimodule; it does not select one.

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 15.119.1, Tag 0B8H](https://stacks.math.columbia.edu/tag/0B8H), for the isomorphism with the base as the meaning of triviality over a commutative ring; Lemma 15.119.2(1)–(2) gives local rank one in this case.
- James Borger and Jaiung Jun, [*Facets of module theory over semirings*](https://arxiv.org/pdf/2405.18645v1), arXiv:2405.18645v1 (28 May 2024), Corollary 11.8, p. 28, for the local rank-one characterization over semirings. The pinned equivalence is the test for global freeness.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible.free_iff_linearEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L236 "Module.Invertible.free_iff_linearEquiv").
