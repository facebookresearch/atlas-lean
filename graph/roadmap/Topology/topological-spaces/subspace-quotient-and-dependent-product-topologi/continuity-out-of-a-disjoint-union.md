# Continuity out of a disjoint union

Let $(X_i)_{i\in I}$ be any family of topological spaces. Give the disjoint union $S=\coprod_{i\in I} X_i$ the sum topology, and write $\iota_i(x)=(i,x)$ for the inclusion of each summand. For a topological space $Y$ and a function $g:S\to Y$,

$$
g\text{ is continuous}\quad\Longleftrightarrow\quad
\text{for every }i\in I,\ g\circ\iota_i:X_i\to Y\text{ is continuous}.
$$

## Sources

- Mathlib, [`continuous_sigma_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Constructions.lean#L1299 "continuous_sigma_iff").
