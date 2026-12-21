# Extended chart at a point

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $M$ be a topological space with a charted-space structure modelled on $H$, let $x\in M$ and let $\varphi$ be the chosen chart at $x$, an open partial homeomorphism from its domain $U\subseteq M$ onto an open set $\varphi(U)\subseteq H$.

The extended chart at $x$ is the partial equivalence from $M$ to $E$ obtained by composing $\varphi$ with $I$: its domain is $U$, its forward map is $I\circ\varphi$, its inverse map is $\varphi^{-1}\circ I^{-1}$, and its target is the set of $y\in I(H)$ with $I^{-1}(y)\in\varphi(U)$.

## Sources

- Mathlib, [`extChartAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L436 "extChartAt").
