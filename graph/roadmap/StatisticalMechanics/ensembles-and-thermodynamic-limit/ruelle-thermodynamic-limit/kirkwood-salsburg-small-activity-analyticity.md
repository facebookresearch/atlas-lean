# Kirkwood–Salsburg equations: analyticity of the correlation functions at small activity

For a stable and regular pair potential, the Kirkwood–Salsburg equations are a contraction on a weighted space of correlation sequences for small activity, so their solution is unique there, analytic in the activity, and the limit of the finite-volume grand-canonical correlation functions.

Let $d\ge1$, $\beta>0$, and let $\Phi:\mathbb{R}^d\to\mathbb{R}\cup\{+\infty\}$ be measurable and even. For a finite configuration $X=(x_1,\dots,x_n)$ put $U(X)=\sum_{i<j}\Phi(x_i-x_j)$ and, for disjoint $X,Y$, $W(X;Y)=\sum_{x\in X,y\in Y}\Phi(x-y)$.

- *Stability:* $U(X)\ge-Bn$ for all $X$ with $n$ points, for some $B\ge0$.
- *Regularity:* $C(\beta)=\int_{\mathbb{R}^d}|e^{-\beta\Phi(x)}-1|\,dx<\infty$.

For an activity $z$, the Kirkwood–Salsburg equations for symmetric correlation functions $\rho=(\rho_n)_{n\ge1}$, with $\rho_0:=1$, read

$$\rho_n(x_1,\dots,x_n)=z\,e^{-\beta W(x_1;x_2,\dots,x_n)}\sum_{m\ge0}\frac1{m!}\int_{(\mathbb{R}^d)^m}\prod_{j=1}^m\bigl(e^{-\beta\Phi(x_1-y_j)}-1\bigr)\rho_{n-1+m}(x_2,\dots,x_n,y_1,\dots,y_m)\,dy,$$

where, by symmetry, $x_1$ may be replaced by any chosen point; one chooses (measurably) a point $x_i$ with $W(x_i;X\setminus x_i)\ge-2B$, which exists by stability. For $\xi>0$ let $E_\xi$ be the Banach space of such sequences with norm $\sup_n\xi^{-n}\operatorname{ess\,sup}|\rho_n|$.

*Theorem.* Suppose $\Phi$ is stable and regular, and put $\xi=C(\beta)^{-1}$ and $z_0=(e^{2\beta B+1}C(\beta))^{-1}$. For complex $|z|<z_0$ the linear part of the Kirkwood–Salsburg map has norm less than one on $E_\xi$, the equations have a unique solution $\rho^{(z)}\in E_\xi$, and it is analytic in $z$ on that disc. For $0<z<z_0$ the grand-canonical correlation functions of cubes $\Lambda\uparrow\mathbb{R}^d$ converge pointwise to $\rho^{(z)}$.

## Context

Graduate and research mathematical physics. The contraction gives the classical Ruelle–Penrose lower bound $(e^{2\beta B+1}C(\beta))^{-1}$ on the radius of analyticity in the activity, the same radius within which the Mayer series for the pressure converges ([Convergence of the Mayer cluster expansion for continuum gases](../../continuous-spin-and-continuum-models/mayer-cluster-and-widom-rowlinson/mayer-cluster-expansion-and-convergence.md)). For superstable, lower regular potentials Ruelle's bounds on the correlation functions of equilibrium states are on [Ruelle's superstability estimates for continuum correlation functions](ruelle-superstability-estimates.md).

## Depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Proof depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Expansion

With the chosen point, $e^{-\beta W}\le e^{2\beta B}$, and the $m$-sum is bounded by $\sum_mC(\beta)^m\xi^{n-1+m}/m!$, so the linear part has norm at most $|z|\xi^{-1}e^{2\beta B}e^{\xi C(\beta)}$, minimized at $\xi=C(\beta)^{-1}$ with value $|z|e^{2\beta B+1}C(\beta)$; the Neumann series gives existence, uniqueness and analyticity, and dominated convergence applied term by term to the finite-volume equations gives the pointwise limit. A good expansion adds planned pages for correlation functions of grand-canonical states, the finite-volume Kirkwood–Salsburg equations and the Banach spaces $E_\xi$, and states uniqueness, analyticity and the infinite-volume limit separately.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific, 1999, doi:10.1142/4090, Ch. 4 (correlation functions and the Kirkwood–Salsburg equations).
