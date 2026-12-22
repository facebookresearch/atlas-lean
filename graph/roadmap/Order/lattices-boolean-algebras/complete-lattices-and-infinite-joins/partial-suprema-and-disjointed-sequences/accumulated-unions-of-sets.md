# Accumulated unions of sets

Let $I$ be a type with a binary comparison $\le$ and let $S$ assign a subset $S(j)$ of a type $X$ to each $j\in I$. The accumulated set at $i\in I$ is the union of the $S(j)$ for which $j\le i$. If there are no such indices the union is empty.

## Sources

- Mathlib, [`Set.accumulate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SetAccumulate.lean#L30 "Set.accumulate").
