# Orbit equation for null Schwarzschild geodesics

For a null geodesic in the equatorial plane of the Schwarzschild exterior with angular momentum $L\ne0$ and impact parameter $b = |L/E|$, the orbit $u = 1/r$ as a function of $\varphi$ satisfies $(du/d\varphi)^2 = b^{-2} - u^2 + 2Mu^3$ and $u'' + u = 3Mu^2$.

Work in geometric units with $M>0$ on the exterior region $r>2M$ of the [Schwarzschild metric](../../black-holes/schwarzschild-metric.md). Let $\lambda\mapsto(t,r,\pi/2,\varphi)$ be an affinely parametrized null geodesic in the plane $\theta = \pi/2$ with nonzero tangent vector, with dots for $d/d\lambda$, and let $E = (1-2M/r)\,\dot t$ and $L = r^2\dot\varphi$ be its [conserved energy and angular momentum](conserved-energy-and-angular-momentum.md). Then $E\ne0$. Suppose $L\ne0$ and put $b = |L/E|$, the impact parameter. Then:

1. $\dot r^2 = E^2 - (1-2M/r)\,L^2/r^2$ along the geodesic.
2. $\varphi$ is strictly monotone in $\lambda$, and $u = 1/r$ as a function of $\varphi$ satisfies

    $$\left(\frac{du}{d\varphi}\right)^2 = \frac1{b^2} - u^2 + 2Mu^3,\qquad \frac{d^2u}{d\varphi^2} + u = 3Mu^2,$$

    the second equation along the whole geodesic, including where $du/d\varphi = 0$.

## Depends on

- [Schwarzschild metric](../../black-holes/schwarzschild-metric.md)
- [Conserved energy and angular momentum along Schwarzschild geodesics](conserved-energy-and-angular-momentum.md)

## Proof depends on

- [Conserved energy and angular momentum along Schwarzschild geodesics](conserved-energy-and-angular-momentum.md)

## Expansion

If $E = 0$ then $\dot t = 0$, and the null condition $(1-2M/r)^{-1}\dot r^2 + r^2\dot\varphi^2 = 0$ forces $\dot\gamma = 0$, excluded by the regularity of this null ray (a constant curve also satisfies the geodesic equation). Part 1 is the null normalization $g(\dot\gamma,\dot\gamma) = 0$ multiplied by $1-2M/r$, with $\dot t$ and $\dot\varphi$ replaced by $E$ and $L$. Since $\dot\varphi = L/r^2\ne0$, $\varphi$ is strictly monotone and $du/d\varphi = -\dot r/L$; dividing part 1 by $L^2$ gives the first-order equation. Differentiating it gives the second-order equation where $du/d\varphi\ne0$. The radial component of the geodesic equation, rewritten with $E$, $L$ and $d/d\lambda = (L u^2)\,d/d\varphi$, gives it everywhere.

The circle $r = 3M$ is a null orbit, as a direct check shows. Take $r = 3M$, $\theta = \pi/2$, a constant $\dot t \ne 0$ and the constant $\dot\varphi = \pm\dot t/(3\sqrt3\,M)$, so that $t$ and $\varphi$ are affine functions of $\lambda$. The tangent is null, because $(1-2M/r)\,\dot t^2 = \dot t^2/3 = r^2\dot\varphi^2$, and $b = |L/E| = 3\sqrt3\,M$. The radial component of the geodesic equation reduces to $\frac{M}{r^2}\big(1-\frac{2M}{r}\big)\dot t^2 = (r-2M)\,\dot\varphi^2$, where both sides equal $\dot t^2/(27M)$. The $\theta$ component $\ddot\theta + \frac2r\,\dot r\,\dot\theta - \sin\theta\cos\theta\,\dot\varphi^2 = 0$ holds because $\cos(\pi/2) = 0$, and the $t$ and $\varphi$ components hold because $r$, $\theta$, $\dot t$ and $\dot\varphi$ are constant.

On this circle $u = 1/(3M)$ solves the second-order orbit equation, since $3Mu^2 = u$ there. For the right side $P(u) = b^{-2} - u^2 + 2Mu^3$ of the first-order equation, $P'(u) = -2u(1-3Mu)$ and $P''(1/(3M)) = 2$, so $u = 1/(3M)$ is a double root of $P$ when $b = 3\sqrt3\,M$. The rays with other values of $b$ are on [the photon-sphere page](../../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md).

## Sources

- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, pp. 173–174, Eqs. (7.35), (7.39) and (7.45)–(7.48) with $\epsilon = 0$: the radial geodesic equation, the normalization of a null geodesic and the radial equation in terms of $E$ and $L$; pp. 172–173, Eq. (7.36): the $\theta$ component of the geodesic equation; pp. 175–177, Eqs. (7.49)–(7.51): the unstable circular null orbit at $r_c = 3GM$.
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), p. 4 of the arXiv version, Eqs. (10)–(13) with $A = 1-2M/r$ and $B = 1/A$ as in Eq. (16): the null condition, the impact parameter $b = |L/E|$ and the orbit equation $d\varphi/dr$, [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
