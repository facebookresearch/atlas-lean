# Disjoint families under satellite exclusion

Let $X$ be a metric space. Suppose $N\in\mathbb N$, $\tau>1$ and there is no satellite configuration with $N+1$ indices at parameter $\tau$ in $X$. For every ball package with centers $c_j\in X$ and positive uniformly bounded radii $r_j$ indexed by an arbitrary type $I$, there are sets $S_i\subseteq I$ for $0\le i<N$ such that:

- for each $i$, the closed balls $C(c_j,r_j)$ for $j\in S_i$ are pairwise disjoint as an indexed family;
- the union of the open balls $B(c_j,r_j)$ over these $i$ and $j\in S_i$ contains the range of the center map.

Neither countability of the index sets nor coverage of the original balls is part of the conclusion.

## Sources

- Mathlib, [`Besicovitch.exist_disjoint_covering_families`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L452-L459).
