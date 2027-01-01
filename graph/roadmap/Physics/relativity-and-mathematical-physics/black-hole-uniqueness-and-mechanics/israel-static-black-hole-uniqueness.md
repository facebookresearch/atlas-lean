# Israel–Bunting–Masood-ul-Alam static black hole uniqueness theorem

An asymptotically flat static vacuum black hole with non-degenerate horizon is the Schwarzschild solution; in particular its horizon is connected, so static vacuum multi-black-hole configurations do not exist.

Setting: signature $(-,+,+,+)$, units $G=c=1$. A static vacuum black hole exterior is a triple $(\Sigma,\gamma,V)$, where $(\Sigma,\gamma)$ is a smooth connected Riemannian $3$-manifold with nonempty compact boundary $\partial\Sigma$, complete up to the boundary, and $V\in C^\infty(\Sigma)$ is positive on the interior, such that $g=-V^2dt^2+\gamma$ satisfies $\mathrm{Ric}(g)=0$ on the product of $\mathbb{R}$ with the interior of $\Sigma$; equivalently, on the interior,

$$
\Delta_\gamma V=0,\qquad \mathrm{Ric}(\gamma)=V^{-1}\nabla^2 V .
$$

The horizon is $\partial\Sigma=\{V=0\}$, assumed non-degenerate: $|\nabla V|_\gamma\neq 0$ on $\partial\Sigma$. Asymptotic flatness means that the complement of a compact subset of $\Sigma$ is diffeomorphic to $\mathbb{R}^3$ minus a closed ball, with $\gamma_{ij}=\delta_{ij}+O(|x|^{-1})$ and $V=1-m|x|^{-1}+O(|x|^{-2})$ for a constant $m$, together with the corresponding decay of first and second derivatives.

**Theorem (Israel 1967; Bunting–Masood-ul-Alam 1987).** Under these hypotheses $m>0$, the boundary $\partial\Sigma$ is connected, and $(\Sigma,\gamma,V)$ is isometric to the time-symmetric exterior slice of the Schwarzschild solution of mass $m$: $\Sigma\cong[2m,\infty)\times S^2$ where, for $r>2m$,

$$
\gamma=\left(1-\frac{2m}{r}\right)^{-1}dr^2+r^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right),\qquad V=\sqrt{1-\frac{2m}{r}} .
$$

At $r=2m$ the coefficient of $dr^2$ is singular; there $\gamma$ and $V$ extend smoothly in the proper distance from $\partial\Sigma$ in place of $r$. Consequently the static domain of outer communications is isometric to the exterior Schwarzschild region. Israel proved the result assuming that the level sets of $V$ are regular, connected and simply connected closed surfaces, so that $\nabla V\neq 0$ and the horizon is connected; Bunting and Masood-ul-Alam removed these assumptions.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci curvature](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Asymptotically flat initial data and ADM mass](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)

## Proof depends on

- [Riemannian positive mass theorem](../positive-mass-and-black-hole-stability/riemannian-positive-mass-theorem.md)
- [Birkhoff's theorem](birkhoff-theorem.md)

## Expansion

(1) Derive the static vacuum equations for $(\Sigma,\gamma,V)$ from $\mathrm{Ric}(g)=0$, including scalar-flatness $R(\gamma)=0$; (2) prove that $|\nabla V|$ is constant on each component of $\partial\Sigma$ (constant surface gravity) and that $\partial\Sigma$ is totally geodesic; (3) establish the Komar identity $m=\frac{1}{4\pi}\int_{\partial\Sigma}|\nabla V|\,dA$, giving $m>0$; (4) form the conformal metrics $\gamma_\pm=\left(\frac{1\pm V}{2}\right)^4\gamma$ and check that both are scalar-flat because $V$ is harmonic, that $\gamma_+$ is asymptotically flat with ADM mass $0$, and that the end of $\gamma_-$ compactifies to a point; (5) glue $(\Sigma,\gamma_+)$ and $(\Sigma,\gamma_-)$ along $\partial\Sigma$ into a complete asymptotically flat $C^{1,1}$ manifold with non-negative scalar curvature and zero mass; (6) apply the rigidity case of the positive mass theorem to conclude that the glued manifold is Euclidean $\mathbb{R}^3$, hence $\gamma$ is conformally flat, $\partial\Sigma$ is one round sphere and the level sets of $V$ are concentric round spheres; (7) deduce spherical symmetry and identify the solution with Schwarzschild by Birkhoff's theorem.

## Sources

- W. Israel, Event horizons in static vacuum space-times, Physical Review 164 (1967), 1776–1779, doi:10.1103/PhysRev.164.1776.
- G. L. Bunting and A. K. M. Masood-ul-Alam, Nonexistence of multiple black holes in asymptotically Euclidean static vacuum space-time, General Relativity and Gravitation 19 (1987), 147–154.
- P. T. Chruściel, J. Lopes Costa and M. Heusler, Stationary black holes: uniqueness and beyond, Living Reviews in Relativity 15 (2012), 7, doi:10.12942/lrr-2012-7.
