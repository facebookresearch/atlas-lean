# Precomposition as a continuous linear map

Let $X$ and $Y$ be topological spaces, $R$ a semiring and $M$ a topological space with the structure of an $R$-module whose addition is a commutative monoid operation. Assume addition is continuous and, for each fixed $r\in R$, the map $m\mapsto r m$ is continuous on $M$.

Write $C(Z,M)$ for the continuous maps from a space $Z$ to $M$, with pointwise operations and the compact-open topology. For a continuous map $u:X\to Y$, **precomposition by $u$** is the continuous $R$-linear map

$$
u^*:C(Y,M)\longrightarrow C(X,M),\qquad g\longmapsto g\circ u.
$$

Source: Mathlib, [`ContinuousMap.compCLM`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Algebra.lean#L624-L627 "ContinuousMap.compCLM").
