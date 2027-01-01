# Orbit equation for timelike geodesics in the Schwarzschild exterior

For a freely falling test particle in the equatorial plane of the Schwarzschild exterior, with energy $E$ and angular momentum $L\ne0$ per unit mass, the orbit $u = 1/r$ as a function of $\varphi$ obeys $u'' + u = M/L^2 + 3Mu^2$ in units $G = c = 1$.

Work in geometric units with $M>0$ on the exterior region $r>2M$ of the [Schwarzschild metric](../black-holes/schwarzschild-metric.md), signature $(-,+,+,+)$. Let $\tau\mapsto(t,r,\theta,\varphi)$ be a timelike geodesic parametrized by proper time, as on [the proper-time page](../general-relativity-foundations/geodesic-motion-proper-time.md), lying in the plane $\theta = \pi/2$ ([any geodesic can be rotated into it](geodesics-of-the-schwarzschild-metric/geodesics-lie-in-a-plane.md)). Write dots for $d/d\tau$, and let $E = (1-2M/r)\,\dot t$ and $L = r^2\dot\varphi$ be its [conserved energy and angular momentum](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md). If $L\ne0$, $\varphi$ is strictly monotone in $\tau$, and $u = 1/r$ as a function of $\varphi$ satisfies

$$\left(\frac{du}{d\varphi}\right)^2 = \frac{E^2-1}{L^2} + \frac{2Mu}{L^2} - u^2 + 2Mu^3,\qquad \frac{d^2u}{d\varphi^2} + u = \frac{M}{L^2} + 3Mu^2.$$

Dropping $3Mu^2$ gives the Newtonian conic $u = (1+e\cos(\varphi-\varphi_0))/p$ with $p = L^2/M$. In SI units $M$ stands for $GM/c^2$ and $L$ for the angular momentum per unit mass divided by $c$; the extra term is $3GMu^2/c^2$.

## Remarks

Carried from the node; now stated by the linked step pages ([conserved energy and angular momentum](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md) and [the timelike radial equation](geodesics-of-the-schwarzschild-metric/timelike-radial-equation.md)):

1. $E = (1-2M/r)\,\dot t$ and $L = r^2\dot\varphi$ are constant along the geodesic.
2. $\dot r^2 = E^2 - (1-2M/r)(1+L^2/r^2)$.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)
- [Proper time and freely falling test particles](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Conserved energy and angular momentum along Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md)

## Proof depends on

- [Conserved energy and angular momentum along Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/conserved-energy-and-angular-momentum.md)
- [Schwarzschild geodesics lie in a plane through the centre](geodesics-of-the-schwarzschild-metric/geodesics-lie-in-a-plane.md)
- [Radial equation for timelike Schwarzschild geodesics](geodesics-of-the-schwarzschild-metric/timelike-radial-equation.md)

## Expansion

Since $\dot\varphi = L/r^2\ne0$, $\varphi$ is strictly monotone and $du/d\varphi = -\dot r/L$. Dividing [the radial equation](geodesics-of-the-schwarzschild-metric/timelike-radial-equation.md) by $L^2$ gives the first-order equation. Differentiating it gives the second-order one where $u'\ne0$; the radial geodesic equation gives it everywhere, circular orbits included.

## Sources

- A. Einstein, Die Grundlage der allgemeinen Relativitätstheorie, *Annalen der Physik* 354 (1916) 769–822, [doi:10.1002/andp.19163540702](https://doi.org/10.1002/andp.19163540702).
- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, Eqs. (7.38)–(7.48): conserved quantities from the Killing vectors, the equatorial plane, the conserved $E$ and $L$ (7.43)–(7.44), and the radial equation with its effective potential (7.47)–(7.48).
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §§1.3.1–1.3.3, Eqs. (1.37)–(1.40) (conserved energy and angular momentum, the normalization and the radial equation) and the two displays before Eq. (1.47) (the first-order equation for $u(\phi)$ and, where $du/d\phi \ne 0$, $u'' + u = GM/l^2 + 3GMu^2/c^2$).
