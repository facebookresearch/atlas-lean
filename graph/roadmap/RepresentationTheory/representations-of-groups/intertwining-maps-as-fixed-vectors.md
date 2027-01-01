# Intertwining maps as fixed vectors in a space of linear maps

Let $G$ be a group, $k$ a commutative ring, and $V$ and $W$ modules over
$k$. Let $\rho$ and $\sigma$ be representations of $G$ on $V$ and $W$,
respectively. The action of $G$ on $\operatorname{Hom}_k(V,W)$ is

$$
g\cdot f=\sigma(g)\circ f\circ\rho(g^{-1}).
$$

A $k$-linear map $f:V\to W$ is fixed by every $g\in G$ under this action
if and only if it intertwines the two representations, that is,

$$
f(\rho(g)v)=\sigma(g)f(v)\qquad(g\in G,\ v\in V).
$$

## Sources

- Mathlib, [`Representation.mem_linHom_invariants_iff_isIntertwining`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Invariants.lean#L97-L105).
