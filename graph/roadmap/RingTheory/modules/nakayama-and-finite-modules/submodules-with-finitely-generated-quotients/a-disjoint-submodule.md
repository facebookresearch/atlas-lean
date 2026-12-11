# Finite generation of a submodule disjoint from one with finitely generated quotient

Let $R$ be a left Noetherian ring with identity, $M$ any left $R$-module, and $S,T\subseteq M$ submodules. Suppose $S\cap T=0$ and $M/T$ is finitely generated. Then $S$ is finitely generated over $R$.

Disjointness makes the restriction $S\to M/T$ injective. There is no assumption that $S+T=M$ or that the ambient module is finitely generated.

## Related results

- [Submodules inherit the Noetherian property](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/submodules.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.CoFG.fg_of_disjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L52 "Submodule.CoFG.fg_of_disjoint").
