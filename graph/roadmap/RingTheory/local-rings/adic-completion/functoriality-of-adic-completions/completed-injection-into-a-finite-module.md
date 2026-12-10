# Completion preserves an injection into a finite module over a Noetherian ring

Let $R$ be a commutative Noetherian ring with identity and $I$ an ideal. Let $f:M\to N$ be an injective $R$-linear map with $N$ finitely generated over $R$. Then the induced map of $I$-adic completions $\widehat f:\widehat M\to\widehat N$ is injective.

## Related results

- [The induced and intrinsic adic topologies on a submodule](https://github.com/facebookresearch/atlas-lean/blob/3f4a43c97b360db039ec26f1b8b809de026c8d08/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/submodule-adic-topology.md)

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.97.1 (Tag 00MA)](https://stacks.math.columbia.edu/tag/00MA), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (1), with both modules stated to be finite. Only the target has an explicit finite-generation hypothesis in the declaration.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (22.17), p. 134, for preservation of injections between finitely generated modules over a Noetherian ring.
- Mathlib: [AdicCompletion.map_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Exactness.lean#L90 "AdicCompletion.map_injective").
