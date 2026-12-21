# Compatibility of direct system maps

Let $I$ be a preorder, let $F_i$ be a type for each $i\in I$, and for each $i\le j$ let $f_{ij}:F_i\to F_j$ be a map. The direct system condition is that $f_{ii}$ is the identity on $F_i$ for every $i$, and $f_{jk}\circ f_{ij}=f_{ik}$ whenever $i\le j\le k$. The condition does not require common upper bounds in $I$.

## Sources

- Mathlib, [`DirectedSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/DirectedInverseSystem.lean#L68 "DirectedSystem").
