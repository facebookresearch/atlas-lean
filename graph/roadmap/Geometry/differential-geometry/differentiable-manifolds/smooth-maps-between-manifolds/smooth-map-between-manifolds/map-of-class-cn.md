# Map of class C^n between charted spaces

Let $𝕜$ be a nontrivially normed field, $E$ and $E'$ normed spaces over $𝕜$, $H$ and $H'$ topological spaces, $I$ a model with corners embedding $H$ into $E$ and $I'$ one embedding $H'$ into $E'$, and $M$ and $M'$ topological spaces charted over $H$ and $H'$ respectively. Let $n$ be a natural number, $\infty$ or $\omega$ (for $n=\infty$, infinitely differentiable; for $n=\omega$, analytic).

A map $f:M\to M'$ is of class $C^n$ (for the models $I$ and $I'$) when it is of class $C^n$ at every point of $M$. That is, for every $x\in M$, $f$ is continuous at $x$ and the map

$$
I'\circ\varphi'\circ f\circ\varphi^{-1}\circ I^{-1}:E\to E'
$$

is of class $C^n$ within $\operatorname{range}(I)$ at $I(\varphi(x))$, in the sense of maps between normed spaces over $𝕜$. Here $\varphi$ is the preferred chart of $M$ at $x$, $\varphi'$ is the preferred chart of $M'$ at $f(x)$, and $\varphi^{-1}$ and $I^{-1}$ are the inverses of $\varphi$ and $I$, extended to all of $H$ and of $E$.

## Sources

- Mathlib, [`ContMDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L211 "ContMDiff").
