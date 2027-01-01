# A free basis for a free product of free groups

Let $(G_i)_{i\in I}$ be a family of groups, each with a free basis $b_i$ indexed by a set $X_i$. Write $j_i:G_i\to\ast_{k\in I}G_k$ for the canonical maps. The free product has a free basis indexed by the disjoint union $\bigsqcup_{i\in I}X_i$, with basis element $j_i(b_i(x))$ at $(i,x)$. The set $I$ and any of the $X_i$ may be empty or infinite.

## Sources

- Mathlib, [`Monoid.CoprodI.FreeGroupBasis.coprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L914 "Monoid.CoprodI.FreeGroupBasis.coprodI").
