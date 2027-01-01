# Deflection of light by a spherical mass

Along a light ray passing a Schwarzschild mass $M$ with impact parameter $b>3\sqrt3\,M$ the azimuth, followed continuously, changes in magnitude by $\pi+\alpha$ with deflection $\alpha = 4M/b + \tfrac{15\pi}{4}(M/b)^2 + O((M/b)^3)$; in SI units the first-order deflection is $4GM/(c^2b)$.

Work in geometric units on the exterior of the [Schwarzschild metric](../black-holes/schwarzschild-metric.md). Let $\lambda\mapsto(t,r,\pi/2,\varphi)$ be an affinely parametrized null geodesic, so that $E = (1-2M/r)\dot t$ and $L = r^2\dot\varphi$ are [constant](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md), with $L\ne0$ and impact parameter $b = |L/E|$, and let $u = 1/r$ follow [the null orbit equation](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md).

If $b>3\sqrt3\,M$, a ray arriving from $r = \infty$ reaches a closest approach $u_0$, the smallest positive root of $1/b^2-u^2+2Mu^3$, and returns to infinity; the total change of $\varphi$ has absolute value $\pi+\alpha$ (it is $-(\pi+\alpha)$ when $L<0$). This is the change of the unwrapped azimuth, not a principal angle between directions: $\alpha$ grows without bound as $b$ decreases to $3\sqrt3\,M$. An incoming ray from infinity with $b<3\sqrt3\,M$ is captured by a Schwarzschild black hole, see [Photon sphere of a Schwarzschild black hole](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md). Here

$$\alpha = 2\int_0^{u_0}\frac{du}{\sqrt{b^{-2}-u^2+2Mu^3}} - \pi = \frac{4M}{b} + \frac{15\pi}{4}\frac{M^2}{b^2} + O\left(\frac{M^3}{b^3}\right).$$

**Scope.** The exterior metric applies only if the ray stays outside the body, so for the Sun $b\ge R_\odot$; a straight-line path through a point mass is not the physical situation. Lensing by galaxies and clusters uses the same first-order law integrated over an extended, projected mass distribution in a thin-lens model, which is a different statement.

## Remarks

Carried from the node; now stated by the linked step pages ([the null orbit equation](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md) and [the weak-field split](weak-field-deflection-and-the-gamma-split.md)):

Then $u = 1/r$ satisfies

$$\left(\frac{du}{d\varphi}\right)^2 = \frac1{b^2} - u^2 + 2Mu^3,\qquad \frac{d^2u}{d\varphi^2} + u = 3Mu^2.$$

**Split of the first-order term.** In isotropic coordinates the weak-field metric is $-(1-2U)\,dt^2 + (1+2\gamma U)\,|d\mathbf x|^2$ with $U = M/|\mathbf x|$, and the first-order deflection is $2(1+\gamma)M/b$; general relativity has $\gamma = 1$. The part $2M/b$ comes from $g_{tt}$ alone and is what a varying-light-speed argument based on the equivalence principle produces; the other $2M/b$ comes from the spatial curvature $g_{ij}$. This split depends on the coordinates; only the total angle between the asymptotic directions is invariant.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Conserved energy and angular momentum along Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md)
- [Orbit equation for null Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md)

## Proof depends on

- [Schwarzschild geodesics lie in a plane through the centre](geodesics-of-the-schwarzschild-metric/geodesics-lie-in-a-plane.md)
- [Orbit equation for null Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md)
- [Photon sphere of a Schwarzschild black hole](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md), item 3 and its expansion: the turning point of the ray
- [Series for the Schwarzschild bending integral](schwarzschild-bending-integral-series.md)

## Expansion

By [the photon-sphere page](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md), whose minimal radius $r_{\min}$ is $1/u_0$, for $b>3\sqrt3\,M$ the right side $P(u) = b^{-2}-u^2+2Mu^3$ of the first-order orbit equation is positive on $[0,u_0)$ and has a simple root at $u_0$. An incoming ray therefore has $u$ increasing in the oriented angle $\operatorname{sgn}(L)\,\varphi$ from $0$ to $u_0$, where $du/d\varphi$ changes sign by the second-order equation, and the outgoing branch is the mirror image. Each branch sweeps the angle $\int_0^{u_0}du/\sqrt{P(u)}$, which gives the exact integral. Its expansion in $M/b$ is [the series for the bending integral](schwarzschild-bending-integral-series.md). The isotropic-coordinate form and the $\gamma$-dependent first-order term are on [the weak-field page](weak-field-deflection-and-the-gamma-split.md).

## Sources

- A. Einstein, Die Grundlage der allgemeinen Relativitätstheorie, *Annalen der Physik* 354 (1916) 769–822, [doi:10.1002/andp.19163540702](https://doi.org/10.1002/andp.19163540702).
- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), chapter on the Schwarzschild solution.
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), Eq. (20) (exact bending integral) and Eqs. (24)–(25) (series with $A_1 = 4$, $A_2 = 15\pi/4$), [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
- C. M. Will, The Confrontation between General Relativity and Experiment, *Living Reviews in Relativity* 17 (2014) 4, [arXiv:1403.7377v1](https://arxiv.org/abs/1403.7377v1), §4.1.1, Eqs. (59)–(60): the deflection $\tfrac12(1+\gamma)\,4M/d$, and the remark that an equivalence-principle derivation (Einstein 1911) gives only the "1/2" part, [doi:10.12942/lrr-2014-4](https://doi.org/10.12942/lrr-2014-4).
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §1.3.5: null geodesics of the Schwarzschild metric and the photon sphere.
