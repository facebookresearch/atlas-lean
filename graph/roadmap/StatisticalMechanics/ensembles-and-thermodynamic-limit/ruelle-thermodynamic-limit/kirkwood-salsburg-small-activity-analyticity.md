# Kirkwood–Salsburg equations: analyticity of the correlation functions at small activity

For a stable and regular pair potential, the Kirkwood–Salsburg equations are a contraction on a weighted space of correlation sequences for small activity, so their solution is unique there, analytic in the activity, and the limit of the finite-volume grand-canonical correlation functions.

Let $d\ge1$, $\beta>0$, and let $\Phi:\mathbb{R}^d\to\mathbb{R}\cup\{+\infty\}$ be measurable and even. For a finite configuration $X=(x_1,\dots,x_n)$ put $U(X)=\sum_{i<j}\Phi(x_i-x_j)$ and, for disjoint $X,Y$, $W(X;Y)=\sum_{x\in X,y\in Y}\Phi(x-y)$.

- *Stability:* $U(X)\ge-Bn$ for all $X$ with $n$ points, for some $B\ge0$.
- *Regularity:* $C(\beta)=\int_{\mathbb{R}^d}|e^{-\beta\Phi(x)}-1|\,dx<\infty$.

For an activity $z$, the Kirkwood–Salsburg equations for symmetric correlation functions $\rho=(\rho_n)_{n\ge1}$, with $\rho_0:=1$, read

$$\rho_n(x_1,\dots,x_n)=z\,e^{-\beta W(x_1;x_2,\dots,x_n)}\sum_{m\ge0}\frac1{m!}\int_{(\mathbb{R}^d)^m}\prod_{j=1}^m\bigl(e^{-\beta\Phi(x_1-y_j)}-1\bigr)\rho_{n-1+m}(x_2,\dots,x_n,y_1,\dots,y_m)\,dy,$$

where, by symmetry, $x_1$ may be replaced by any chosen point; one chooses, measurably and independently of the order in which the points are listed, a point $x_i$ with $W(x_i;X\setminus x_i)\ge-2B$, which exists by stability (for example the lexicographically least such point). For $\xi>0$ let $E_\xi$ be the Banach space of such sequences with norm $\sup_n\xi^{-n}\operatorname{ess\,sup}|\rho_n|$.

For a cube $\Lambda$ and $z>0$, the grand-canonical correlation functions with no particles outside $\Lambda$ are

$$\rho_{\Lambda,n}(x)=\frac1{\Xi_\Lambda}\sum_{k\ge0}\frac{z^{n+k}}{k!}\int_{\Lambda^k}e^{-\beta U(x,y)}\,dy\quad(x\in\Lambda^n),\qquad\Xi_\Lambda=\sum_{k\ge0}\frac{z^k}{k!}\int_{\Lambda^k}e^{-\beta U(y)}\,dy,$$

where $U(x,y)$ is the energy of the points of $x$ and $y$ together, and $\rho_{\Lambda,n}(x)=0$ for $x\notin\Lambda^n$.

*Theorem.* Suppose $\Phi$ is stable and regular with $C(\beta)>0$, and put $\xi=C(\beta)^{-1}$ and $z_0=(e^{2\beta B+1}C(\beta))^{-1}$. For complex $|z|<z_0$ the linear part of the Kirkwood–Salsburg map has norm less than one on $E_\xi$, the equations have a unique solution $\rho^{(z)}\in E_\xi$, and it is analytic in $z$ on that disc. For $0<z<z_0$ the grand-canonical correlation functions $\rho_{\Lambda,n}$ of cubes $\Lambda\uparrow\mathbb{R}^d$ converge pointwise to the representative of $\rho^{(z)}$ obtained by summing the Neumann series of the equations pointwise; elements of $E_\xi$ are otherwise defined only up to null sets.

## Context

Graduate and research mathematical physics. The contraction gives the classical Ruelle–Penrose lower bound $(e^{2\beta B+1}C(\beta))^{-1}$ on the radius of analyticity in the activity, the same radius within which the Mayer series for the pressure converges ([Convergence of the Mayer cluster expansion for continuum gases](../../continuous-spin-and-continuum-models/mayer-cluster-and-widom-rowlinson/mayer-cluster-expansion-and-convergence.md)). For superstable, lower regular potentials Ruelle's bounds on the correlation functions of equilibrium states are on [Ruelle's superstability estimates for continuum correlation functions](ruelle-superstability-estimates.md).

## Depends on

- [Continuum grand-canonical partition function and grand potential](../ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md)
- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Proof depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](ruelle-stability-and-temperedness.md)

## Expansion

The proof given here is derived on this page: the equations in a cube, a contraction bound that is the same for all cubes, and dominated convergence. Put $f=e^{-\beta\Phi}-1$, and let $x\setminus x_i$ be the list $x$ without its $i$-th point.

**Equations in a cube.** Let $z>0$, $x\in\Lambda^n$ and $y\in\Lambda^k$. By stability $e^{-\beta U(x,y)}\le e^{\beta B(n+k)}$, and $\Xi_\Lambda\ge1$. So the series converge, and $\rho_{\Lambda,n}\le(ze^{\beta B})^n\exp(ze^{\beta B}|\Lambda|)$. Separate $x_1$ from the other points:

$$e^{-\beta U(x,y)}=e^{-\beta W(x_1;x\setminus x_1)}\,e^{-\beta U(x\setminus x_1,y)}\prod_{j=1}^k\bigl(1+f(x_1-y_j)\bigr).$$

Expand the product over the subsets of $\{1,\dots,k\}$. By symmetry all subsets with $m$ elements give the same integral over $y$, and $\binom km/k!=1/(m!\,l!)$ with $l=k-m$. With the weights $z^{n+k}$, the sum over $l$ of the integrals over the $l$ points outside the subset is $z\,\Xi_\Lambda/m!$ times $\rho_{\Lambda,n-1+m}$ at the points of $x\setminus x_1$ and the $m$ points of the subset. The order of summation does not matter: the term with $m$ and $l$ is at most $e^{-\beta W(x_1;x\setminus x_1)}z^{n+m+l}C(\beta)^m|\Lambda|^le^{\beta B(n-1+m+l)}/(m!\,l!)$ in absolute value, and these bounds have a finite sum. So $\rho_\Lambda$, with $\rho_{\Lambda,0}=1$, satisfies the Kirkwood–Salsburg equations at every $x\in\Lambda^n$; the integrals may run over $(\mathbb{R}^d)^m$, because $\rho_\Lambda$ vanishes outside the cube. The same holds with any other point of $x$ in the place of $x_1$.

**Contraction.** Since $\sum_iW(x_i;x\setminus x_i)=2U(x)\ge-2Bn$, there is a point to choose. Let $K$ be the linear map that sends $\theta$ to the right-hand side of the equations with the chosen point, without the factor $z$ and with $\theta_0=0$; by Fubini's theorem it respects equality almost everywhere. With $e_1=(1,0,0,\dots)$, the equations for the chosen point are $\rho=ze_1+zK\rho$. With the chosen point, $e^{-\beta W}\le e^{2\beta B}$, and the $m$-sum is bounded by $\sum_mC(\beta)^m\xi^{n-1+m}/m!$ times the norm of $\theta$, so the linear part $zK$ has norm at most $|z|\xi^{-1}e^{2\beta B}e^{\xi C(\beta)}$, minimized at $\xi=C(\beta)^{-1}$ with value $|z|e^{2\beta B+1}C(\beta)=|z|/z_0$. So for $|z|<z_0$ the Neumann series $\rho^{(z)}=\sum_{j\ge0}z^{j+1}K^je_1$ is the only solution of $\rho=ze_1+zK\rho$ in $E_\xi$. It is a power series in $z$, hence analytic, and it is symmetric, because the choice does not depend on the order of the points. At every point $|(K^je_1)_n|\le z_0^{-j}\xi^{n-1}$, so the series also converges pointwise. Every solution of the Kirkwood–Salsburg equations solves $\rho=ze_1+zK\rho$ as well, which gives uniqueness.

**Limit.** Let $0<z<z_0$, and let $\chi_\Lambda$ multiply the $n$-th function by the indicator function of $\Lambda^n$. Then $\rho_\Lambda=z\chi_\Lambda e_1+z\chi_\Lambda K\rho_\Lambda$ at every point, and $\sup_n\xi^{-n}\sup|\rho_{\Lambda,n}|$ is finite, because $ze^{\beta B}<\xi$. The bounds for $K$ hold for $\chi_\Lambda K$ too, so $\rho_\Lambda=\sum_{j\ge0}z^{j+1}(\chi_\Lambda K)^j\chi_\Lambda e_1$ at every point. As $\Lambda\uparrow\mathbb{R}^d$, the $j$-th term converges to $z^{j+1}K^je_1$ at every point, by induction on $j$ and dominated convergence: when $K$ is applied to the function with index $j$, the integrand of the $m$-th term is at most $z_0^{-j}\xi^{n-2+m}\prod_l|f(x_i-y_l)|$, with integral $z_0^{-j}\xi^{n-2}$, and $\sum_m1/m!$ converges. The bound $z^{j+1}z_0^{-j}\xi^{n-1}$ on the $j$-th term is the same for all cubes, so $\rho_{\Lambda,n}\to\rho^{(z)}_n$ at every point.

**The other choices of the point.** For $0<z<z_0$ the same dominated convergence carries the equations in a cube, with any point of $x$ in the place of $x_1$, over to $\rho^{(z)}$. Both sides are power series in $z$ that converge for $|z|<z_0$, so they agree on the whole disc, and $\rho^{(z)}$ solves the Kirkwood–Salsburg equations.

A good expansion adds planned pages for correlation functions of grand-canonical states, the finite-volume Kirkwood–Salsburg equations and the Banach spaces $E_\xi$, and states uniqueness, analyticity and the infinite-volume limit separately.

## Sources

- F. Frommer, *The Kirkwood closure point process: A solution of the Kirkwood–Salsburg equations for negative activities*, preprint, 2025, [arXiv:2506.08242](https://arxiv.org/abs/2506.08242), Section 2.2, equations (16)–(22), for the operator with a chosen point, the weighted norm with the bound, the equations in a bounded set and the radius $z_0$, and Section 4, equations (34), (35) and (37), which recall the infinite-volume equations, the limit and the equations without a choice of the point. The proof above is derived here; it does not use the book listed last, which was not read for it.
- T. Kuna, J. L. Lebowitz and E. R. Speer, *Realizability of point processes*, Journal of Statistical Physics 129 (2007), 417–439, doi:10.1007/s10955-007-9393-y, p. 424 (the scheme of the contraction argument) and Appendix 2, (9.4)–(9.6), p. 437 (the same estimate for a related operator).
- D. Ruelle, *Correlation functions of classical gases*, Annals of Physics 25 (1963), 109–120, doi:10.1016/0003-4916(63)90336-1, abstract (the limit of an infinite system and analyticity in the activity).
- D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific, 1999, doi:10.1142/4090, Ch. 4 (correlation functions and the Kirkwood–Salsburg equations).
