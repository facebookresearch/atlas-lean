# Differentiability of a map at a point

Let $\mathbb{K}$ be a nontrivially normed field, and let $E$ and $E'$ be normed spaces over $\mathbb{K}$. Let $I$ be a model with corners on $E$ with model space $H$, and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ and $M'$ be topological spaces with atlases of charts to $H$ and $H'$; no smoothness of the transition maps is assumed.

A map $f:M\to M'$ is differentiable at $x\in M$ when both of the following hold, where $\phi$ is the preferred chart of $M$ at $x$ and $\chi$ the preferred chart of $M'$ at $f(x)$:

1. $f$ is continuous at $x$;
2. the map $I'\circ\chi\circ f\circ\phi^{-1}\circ I^{-1}$ from $E$ to $E'$ is Fréchet differentiable over $\mathbb{K}$ at the point $I(\phi(x))$, within the range of $I$.

Continuity is part of the definition; it is not deduced from the condition in charts.

## Sources

- Mathlib, [`MDifferentiableAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L248 "MDifferentiableAt").
