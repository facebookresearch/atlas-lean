# Structomorphism between charted spaces

Let $H$ be a topological space, $G$ a structure groupoid on $H$, and $M$ and $M'$ topological spaces that are charted spaces modelled on $H$. A $G$-structomorphism from $M$ to $M'$ is a homeomorphism $f:M\to M'$ such that, for every chart $c$ in the atlas of $M$ and every chart $c'$ in the atlas of $M'$, the map $c'\circ f\circ c^{-1}$ belongs to $G$. Here $c'\circ f\circ c^{-1}$ is the open partial homeomorphism of $H$ with domain $\{y\in\operatorname{target}(c):f(c^{-1}(y))\in\operatorname{source}(c')\}$.

Neither $M$ nor $M'$ is assumed to have groupoid $G$.

## Sources

- Mathlib, [`Structomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/HasGroupoid.lean#L364 "Structomorph").
