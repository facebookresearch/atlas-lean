# Class C^n at a point in extended charts

Let $𝕜$ be a nontrivially normed field, $E$ and $E'$ normed spaces over $𝕜$, $H$ and $H'$ topological spaces, $I$ a model with corners embedding $H$ into $E$ and $I'$ one embedding $H'$ into $E'$, and $M$ and $M'$ topological spaces charted over $H$ and $H'$ respectively. Let $n$ be a natural number, $\infty$ or $\omega$ (for $n=\infty$, infinitely differentiable; for $n=\omega$, analytic).

Let $f:M\to M'$ and $x\in M$. Let $\psi=I\circ\varphi$ be the extended chart of $M$ at $x$, where $\varphi$ is the preferred chart at $x$, and $\psi'=I'\circ\varphi'$ the extended chart of $M'$ at $f(x)$, where $\varphi'$ is the preferred chart at $f(x)$. Let $\psi^{-1}=\varphi^{-1}\circ I^{-1}:E\to M$ be the inverse of $\psi$, extended to all of $E$. Then $f$ is of class $C^n$ at $x$ if and only if $f$ is continuous at $x$ and $\psi'\circ f\circ\psi^{-1}$ is of class $C^n$ within $\operatorname{range}(I)$ at $\psi(x)$, as a map from $E$ to $E'$.

## Sources

- Mathlib, [`contMDiffAt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L184 "contMDiffAt_iff").
