# Homomorphisms preserving all meets and joins of complete lattices

Let $L$ and $M$ be complete lattices. A complete lattice homomorphism consists of a function $f:L\to M$ such that for each subset $S\subseteq L$, $f(\inf S)=\inf f(S)$ and $f(\sup S)=\sup f(S)$, where $f(S)$ is its image. This includes the empty subset: its infimum is top and its supremum is bottom.

## Sources

- Mathlib, [`CompleteLatticeHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Hom/CompleteLattice.lean#L71 "CompleteLatticeHom").
