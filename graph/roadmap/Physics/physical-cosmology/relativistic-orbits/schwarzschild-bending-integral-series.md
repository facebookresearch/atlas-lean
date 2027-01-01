# Series for the Schwarzschild bending integral

For $b>3\sqrt3\,M$, the bending integral $2\int_0^{u_0}(b^{-2}-u^2+2Mu^3)^{-1/2}\,du - \pi$ equals $4M/b + \tfrac{15\pi}{4}(M/b)^2 + O((M/b)^3)$ as $M/b\to0$.

Fix $M>0$. For $b>3\sqrt3\,M$ let $u_0$ be the smallest positive root of $P(u) = b^{-2} - u^2 + 2Mu^3$, and define

$$\alpha(b) = 2\int_0^{u_0}\frac{du}{\sqrt{P(u)}} - \pi .$$

With $r=1/u$ one has $P(u) = (r^3-b^2r+2Mb^2)/(b^2r^3)$, so $1/u_0$ is the minimal radius $r_{\min}$ of [the photon-sphere page](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md), the largest root of $r^3-b^2r+2Mb^2$, which is simple. The integral converges, because $u_0$ is a simple root and $P>0$ on $[0,u_0)$. As $M/b\to0$,

$$u_0 = \frac1b\Big(1 + \frac Mb + O\big((M/b)^2\big)\Big),\qquad \alpha(b) = \frac{4M}{b} + \frac{15\pi}{4}\frac{M^2}{b^2} + O\left(\frac{M^3}{b^3}\right).$$

## Depends on

- [Photon sphere of a Schwarzschild black hole](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md), item 3 and its expansion

## Proof depends on

- [Photon sphere of a Schwarzschild black hole](../black-holes/photon-sphere-of-a-schwarzschild-black-hole.md), item 3 and its expansion

## Expansion

With $r_0 = 1/u_0$, $h = M/r_0$ and the substitution $u = u_0x$, the closest-approach relation $b^{-2} = u_0^2(1-2h)$ turns the integral into $\int_0^1 dx\,(1-x^2)^{-1/2}\,(1-2h(1-x^3)/(1-x^2))^{-1/2}$. Since $h<1/3$ and $(1-x^3)/(1-x^2)$, extended by $3/2$ at $x=1$, is at most $3/2$ on $[0,1]$, the second factor expands in a binomial series. Integrating term by term gives $\alpha = 4h + (-4+\tfrac{15\pi}4)h^2 + O(h^3)$. Inverting $r_0/b = \sqrt{1-2h}$ as $r_0 = b(1 - M/b + O((M/b)^2))$ converts this to the series in $M/b$.

## Sources

- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), pp. 4–5 of the arXiv version: Eq. (15) (the bending angle as an integral), Eqs. (17)–(19) ($r_0$ in terms of $b$), Eqs. (20)–(23) (the exact Schwarzschild integral and its expansion in $h = M/r_0$) and Eqs. (24)–(25) (the series in $M/b$ with $A_1 = 4$, $A_2 = 15\pi/4$), [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
