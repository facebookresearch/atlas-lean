# Compatibility of direct system maps

Let $I$ be a preorder, let $F_i$ be a type for each $i\in I$, and for each $i\le j$ let $f_{ij}:F_i\to F_j$ be a map. The direct system condition is that $f_{ii}$ is the identity on $F_i$ for every $i$, and $f_{jk}\circ f_{ij}=f_{ik}$ whenever $i\le j\le k$. The condition does not require common upper bounds in $I$.

## Idea

Think of the maps as changes of stage: an intermediate stop must not change the value that arrives at the final stage.

## Statements

- [Compatibility of direct system maps (`DirectedSystem`)](compatibility-of-direct-system-maps.md).
