# Bending integral of a static spherically symmetric metric

For a static, spherically symmetric, asymptotically flat metric $-A(r)\,dt^2 + B(r)\,dr^2 + r^2\,d\Omega^2$, a light ray with impact parameter $b$ and closest approach $r_0$ has $A(r_0)/r_0^2 = 1/b^2$, and it is bent between its asymptotic directions by $\alpha = 2\int_{r_0}^\infty r^{-2}\sqrt{AB/(b^{-2}-A/r^2)}\,dr - \pi$.

Work in geometric units. Let

$$ds^2 = -A(r)\,dt^2 + B(r)\,dr^2 + r^2\big(d\theta^2 + \sin^2\theta\,d\varphi^2\big)$$

on a region $r > r_1$ through which the light rays considered pass. Assume $A$ and $B$ are smooth and positive there, with $A(r)\to1$ and $B(r)\to1$ as $r\to\infty$. Let $s\mapsto(t,r,\pi/2,\varphi)$ be an affinely parametrized null geodesic in the equatorial plane, with dots for $d/ds$.

1. $E = A\,\dot t$ and $L = r^2\dot\varphi$ are constant along the geodesic. Suppose $E\ne0$ and $L\ne0$, and put $b = |L/E|$, the impact parameter.
2. $\dot r^2 = L^2\,\big(b^{-2} - A/r^2\big)/(AB)$. At a point where $\dot r = 0$, at radius $r_0$, we have $A(r_0)/r_0^2 = 1/b^2$.
3. Where $\dot r\ne0$, $\varphi$ is a function of $r$ along the geodesic, with

    $$\left|\frac{d\varphi}{dr}\right| = \frac1{r^2}\sqrt{\frac{AB}{b^{-2} - A/r^2}}\,.$$

4. Suppose the ray comes from and returns to the asymptotically flat region, with closest approach $r_0$. Then the angle $\alpha$ between its asymptotic directions, the total change of $\varphi$ minus $\pi$, is

    $$\alpha = 2\int_{r_0}^\infty \frac1{r^2}\sqrt{\frac{AB}{b^{-2} - A/r^2}}\,dr - \pi .$$

## Remarks

The [Schwarzschild metric](../black-holes/schwarzschild-metric.md) is the case $A = 1 - 2M/r$, $B = 1/A$. Keeton and Petters, Eq. (16), write it in this form, and their Eq. (20) is the resulting integral. See also [the orbit equation for null Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md) and [the series for the Schwarzschild bending integral](schwarzschild-bending-integral-series.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), §III.A, pp. 3–4 of the arXiv version, Eqs. (4)–(15), in that version's numbering. The pages give: the metric in the form (5), with $A$ and $B$ positive outside the lens and tending to $1$ at infinity (assumption A1 and the paragraph after Eq. (4)); the restriction to the equatorial plane (6); the constants $E$ and $L$ (8)–(9); the radial equation (11); the closest-approach relation (12); the orbit equation (13), whose sign records whether $r$ increases or decreases along $\varphi$; and the bending angle (15). Eqs. (16) and (20) give the Schwarzschild case. [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
