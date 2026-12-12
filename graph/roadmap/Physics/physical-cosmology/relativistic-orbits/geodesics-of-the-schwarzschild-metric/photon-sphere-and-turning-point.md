# Turning point of a null Schwarzschild ray and the photon sphere

For $b>0$ the cubic $b^{-2} - u^2 + 2Mu^3$ has a root in $(0, 1/(3M)]$ exactly when $b\ge3\sqrt3\,M$; for $b>3\sqrt3\,M$ its smallest positive root is simple and lies below $1/(3M)$, and at $b = 3\sqrt3\,M$ the root $u = 1/(3M)$ is double: the circular null orbit at $r = 3M$.

Fix $M>0$ and $b>0$, and let

$$P(u) = \frac1{b^2} - u^2 + 2Mu^3,$$

the right side of the [null orbit equation](null-orbit-equation.md), for $u = 1/r$ in the exterior range $0\le u<1/(2M)$.

1. On $[0, 1/(2M)]$ the function $u^2 - 2Mu^3$ increases on $[0, 1/(3M)]$, decreases on $[1/(3M), 1/(2M)]$, and has maximum value $1/(27M^2)$ at $u = 1/(3M)$.
2. If $b<3\sqrt3\,M$, then $P>0$ on $[0, 1/(2M)]$.
3. If $b = 3\sqrt3\,M$, then $u = 1/(3M)$ is a double root of $P$ and $P>0$ on the rest of $[0, 1/(2M)]$. The circle $r = 3M$, $\theta = \pi/2$, traversed with $b = 3\sqrt3\,M$, is a null geodesic.
4. If $b>3\sqrt3\,M$, then $P$ has a smallest positive root $u_0$, with $0<u_0<1/(3M)$; it is simple, $P'(u_0)<0$, and $P>0$ on $[0, u_0)$.

## Depends on

- [Orbit equation for null Schwarzschild geodesics](null-orbit-equation.md)

## Proof depends on

- [Orbit equation for null Schwarzschild geodesics](null-orbit-equation.md): the cubic $P$ and the orbit equations it governs

## Expansion

Part 1: the derivative of $u^2 - 2Mu^3$ is $2u(1-3Mu)$. Hence $P$ decreases from $P(0) = b^{-2}>0$ to $b^{-2} - 1/(27M^2)$ on $[0, 1/(3M)]$ and then increases. Parts 2 to 4 follow by comparing $b^{-2}$ with $1/(27M^2)$; on $(0, 1/(3M))$ one has $P'(u) = -2u(1-3Mu)<0$, so the root of part 4 is simple. Part 3 also uses $P'(1/(3M)) = 0$, and $u = 1/(3M)$ solves the second-order equation since $3M u^2 = u$ there. That the circle is a null geodesic is a direct check: with $r = 3M$ and constant $\dot t$, $\dot\varphi$, the null condition gives $\dot\varphi/\dot t = \pm 1/(3\sqrt3\,M)$, so $b = |L/E| = 3\sqrt3\,M$, and the radial geodesic equation $\frac{M}{r^2}(1-\frac{2M}{r})\dot t^2 = (r-2M)\dot\varphi^2$ holds for that ratio; the other components hold trivially.

## Sources

- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, pp. 175–177, Eqs. (7.48)–(7.51): the effective potential, the condition for circular orbits and, for $\epsilon = 0$, the unstable circular null orbit at $r_c = 3GM$ at the top of the potential barrier.
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: static, spherically symmetric black holes, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), pp. 4–5 of the arXiv version, Eqs. (12) and (17)–(18) and the paragraph after Eq. (22): closest approach $r_0$ with $b^{-2} = (1-2M/r_0)/r_0^2$, and the ray outside the photon sphere at $3M$, [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
