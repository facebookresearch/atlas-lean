# Gluing across the boundary of a set

Let $S$ be a subset of a topological space $X$ and let $f,g:X\to Y$, where $Y$ is a topological space. Suppose $f$ is continuous on $\overline S$, $g$ is continuous on the closure of $X\setminus S$, and $f(x)=g(x)$ for each $x$ on the boundary of $S$. The function equal to $f$ on $S$ and to $g$ outside $S$ is continuous on $X$.

## Sources

Source: Mathlib, [`continuous_piecewise`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Piecewise.lean#L125 "continuous_piecewise").
