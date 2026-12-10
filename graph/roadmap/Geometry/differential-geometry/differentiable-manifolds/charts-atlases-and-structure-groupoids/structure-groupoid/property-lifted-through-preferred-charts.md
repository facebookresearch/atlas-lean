# Property lifted through the preferred charts

Let $M$ be a charted space modelled on a topological space $H$, and $M'$ one modelled on a topological space $H'$. Let $P$ be a property of triples $(g,s,y)$ made of a function $g:H\to H'$, a set $s\subseteq H$ and a point $y\in H$. A function $f:M\to M'$ satisfies the lifted property of $P$ when, for every $x\in M$:

1. $f$ is continuous at $x$; and
2. $P(\varphi'\circ f\circ\varphi^{-1},H,\varphi(x))$ holds, where $\varphi$ is the preferred chart of $M$ at $x$, $\varphi'$ is the preferred chart of $M'$ at $f(x)$, and $\varphi^{-1}:H\to M$ is the inverse of $\varphi$ extended to all of $H$.

No condition on $P$ (such as invariance under a groupoid) is assumed.

## Sources

- Mathlib, [`ChartedSpace.LiftProp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalInvariantProperties.lean#L182 "ChartedSpace.LiftProp").
