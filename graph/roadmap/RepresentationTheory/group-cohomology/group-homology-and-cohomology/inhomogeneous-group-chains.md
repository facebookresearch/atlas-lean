# Inhomogeneous group chains

Let $k$ be a commutative ring, $G$ a group and $A$ a $k$-module with a left action $\rho$ of $G$ by $k$-linear automorphisms. In degree $n\ge 0$ the inhomogeneous chain complex has the $k$-module

$$
C_n(G;A)=\bigoplus_{t\in G^n} A
$$

of finitely supported functions from $G^n$ to $A$. Write $\delta_t(a)$ for the function with value $a\in A$ at $t$ and zero elsewhere. The empty tuple indexes the single copy of $A$ in degree zero.

For $n\ge 1$ and $t=(g_1,\ldots,g_n)$, let $t_0$ omit the first entry and $t_n$ omit the last. For $1\le i<n$, form $t_i$ by replacing $g_i,g_{i+1}$ with their product $g_i g_{i+1}$ in that order. The differential $\partial_n:C_n(G;A)\to C_{n-1}(G;A)$ is the $k$-linear map given by

$$
\partial_n\delta_t(a)=\delta_{t_0}\bigl(\rho(g_1^{-1})a\bigr)+\sum_{i=1}^n(-1)^i\delta_{t_i}(a).
$$

In degree one both omissions give the empty tuple. The differential out of degree zero is zero.

## Sources

- Mathlib, [`groupHomology.inhomogeneousChains`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/Basic.lean#L149-L160), its [differential on a single tuple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/Basic.lean#L119-L135) and the [tuple contraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/Tuple/Basic.lean#L1290-L1293).
