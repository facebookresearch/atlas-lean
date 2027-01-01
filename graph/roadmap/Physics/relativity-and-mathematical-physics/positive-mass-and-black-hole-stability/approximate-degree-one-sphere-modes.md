# Approximate degree-one basis on a sphere

Let $(S,\gamma)$ be a smooth Riemannian two-sphere, let $dA_\gamma$ be its area measure, and set $A=\operatorname{Area}_\gamma(S)$ and $r=\sqrt{A/(4\pi)}$. Use the Laplacian $\Delta_\gamma=\operatorname{div}_\gamma\operatorname{grad}_\gamma$. For a common error tolerance $0<\eta<1/9$, an approximate degree-one basis is an ordered triple of smooth real functions $(J^{(0)},J^{(+)},J^{(-)})$ such that, for all $p,q\in\{0,+,-\}$,

$$
\sup_{x\in S}\bigl|r^2\Delta_\gamma J^{(p)}(x)+2J^{(p)}(x)\bigr|\le\eta,\qquad
\left|\frac1A\int_S J^{(p)}J^{(q)}\,dA_\gamma-\frac{\delta_{pq}}3\right|\le\eta,\qquad
\left|\frac1A\int_S J^{(p)}\,dA_\gamma\right|\le\eta.
$$

Here $\delta_{pq}$ is $1$ for $p=q$ and $0$ otherwise. Shen states the three conditions with errors of order $O(\varepsilon)$ for sufficiently small $\varepsilon$; the supremum norm for the Laplacian residual and the numerical cap $\eta<1/9$ are explicit conventions for the formulation above. The cap makes the normalized Gram matrix strictly diagonally dominant, so the three functions are linearly independent.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Shen, "Construction of GCM hypersurfaces in perturbations of Kerr", Annals of PDE 9 (2023), article 11, doi:10.1007/s40818-023-00152-x; arXiv:2205.12336v2, §2.5, Definition 2.6, equation (2.13), p. 21.
