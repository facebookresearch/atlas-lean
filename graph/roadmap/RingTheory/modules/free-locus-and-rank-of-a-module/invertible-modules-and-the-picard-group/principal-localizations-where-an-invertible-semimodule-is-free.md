# A finite cover by principal localizations where an invertible semimodule is free

Let $R$ be a commutative semiring with identity. Let $L$ be an invertible $R$-semimodule. There is a finite subset $S\subseteq R$ which generates the unit ideal and has the following property: for each $s\in S$, the localization $L_s$ is free over $R_s$. Here $L_s$ and $R_s$ are obtained by inverting the powers of that one element $s$. The condition on $S$ is generation of the unit ideal, not that each $s$ is itself a unit.

## Sources

- James Borger and Jaiung Jun, [*Facets of module theory over semirings*](https://arxiv.org/pdf/2405.18645v1), arXiv:2405.18645v1 (28 May 2024), Theorem 11.7 and its proof, p. 28, for freeness on a finite principal cover, with Proposition 11.6(1), p. 26, for generation of the unit ideal. The pinned conclusion records freeness of each localization and does not specify its basis.
- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.119.2, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I), equivalence of (1) and (2), over a commutative ring.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible.exists_finset_free_localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L378 "Module.Invertible.exists_finset_free_localization").
