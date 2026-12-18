# Map of class C^n within a set at a point

Let $𝕜$ be a nontrivially normed field, $E$ and $E'$ normed spaces over $𝕜$, $H$ and $H'$ topological spaces, $I$ a model with corners embedding $H$ into $E$ and $I'$ one embedding $H'$ into $E'$, and $M$ and $M'$ topological spaces charted over $H$ and $H'$ respectively. Let $n$ be a natural number, $\infty$ or $\omega$ (for $n=\infty$, infinitely differentiable; for $n=\omega$, analytic).

A map $f:M\to M'$ is of class $C^n$ within a set $s\subseteq M$ at a point $x\in M$ (for the models $I$ and $I'$) when both of the following hold:

1. $f$ is continuous within $s$ at $x$;
2. writing $\varphi$ for the preferred chart of $M$ at $x$ and $\varphi'$ for the preferred chart of $M'$ at $f(x)$, the map $I'\circ\varphi'\circ f\circ\varphi^{-1}\circ I^{-1}:E\to E'$ is of class $C^n$ within the set $\{z\in\operatorname{range}(I):\varphi^{-1}(I^{-1}(z))\in s\}$ at the point $I(\varphi(x))$, in the sense of maps between normed spaces over $𝕜$.

Here $\varphi^{-1}$ and $I^{-1}$ are the inverses of $\varphi$ and $I$, extended to all of $H$ and of $E$.

## Sources

- Mathlib, [`ContMDiffWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L170 "ContMDiffWithinAt").
