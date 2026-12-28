# Accumulated intersections of sets

Let $I$ be a type with a binary comparison $\le$ and let $S$ assign a subset $S(j)$ of a type $X$ to each $j\in I$. The dissipated set at $i\in I$ is the intersection of $S(j)$ over all $j\le i$. If there are no such indices, the intersection is all of $X$.

## Sources

- Mathlib, [`Set.dissipate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SetDissipate.lean#L25 "Set.dissipate").
