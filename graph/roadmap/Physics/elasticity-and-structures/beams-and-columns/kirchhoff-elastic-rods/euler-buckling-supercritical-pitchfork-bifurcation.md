# Euler buckling critical load and supercritical pitchfork post-buckling branch

For a simply supported planar Euler elastica of length $L > 0$ and bending stiffness $B > 0$, the straight state is the unique equilibrium below $P_{\mathrm{cr}} = \pi^2 B / L^2$ and undergoes a supercritical pitchfork bifurcation at $P_{\mathrm{cr}}$ with post-buckling end-angle scaling $\theta_{\max} \sim \sqrt{8(P - P_{\mathrm{cr}})/P_{\mathrm{cr}}}$.

**Theorem.** Consider the simply supported planar Euler elastica boundary-value problem on $[0, L]$ ($L > 0$, $B > 0$, $P > 0$):

$$
B \theta''(s) + P \sin\theta(s) = 0, \qquad \theta'(0) = \theta'(L) = 0.
$$

**1. (Uniqueness of the straight equilibrium below critical load.)** For $0 < P \le P_{\mathrm{cr}} = \pi^2 B / L^2$, the only solution with $|\theta(s)| < \pi$ everywhere on $[0, L]$ is the trivial straight rod $\theta \equiv 0$.

**2. (Exact elliptic period relation and supercritical pitchfork.)** For every $P > P_{\mathrm{cr}}$, there exists a unique first-mode buckled solution pair $\pm\theta_P$ characterized by $\theta_P$ strictly decreasing on $[0, L]$ with $\theta_P(0) = \theta_{\max} \in (0, \pi)$ and $\theta_P(L/2) = 0$, determined by the complete elliptic integral of the first kind

$$
K(k) = \int_0^{\pi/2} \frac{d\varphi}{\sqrt{1 - k^2 \sin^2\varphi}}, \qquad \sqrt{\frac{P}{P_{\mathrm{cr}}}} = \frac{2}{\pi}\, K\!\left(\sin\frac{\theta_{\max}}{2}\right).
$$

As $P \downarrow P_{\mathrm{cr}}$, expanding $K(k) = \frac{\pi}{2}(1 + \frac{1}{4}k^2 + O(k^4))$ yields the supercritical pitchfork asymptotic law

$$
\frac{P}{P_{\mathrm{cr}}} = 1 + \frac{\theta_{\max}^2}{8} + O(\theta_{\max}^4), \qquad \theta_{\max} = \sqrt{8\,\frac{P - P_{\mathrm{cr}}}{P_{\mathrm{cr}}}} + O\!\left(\left(\frac{P - P_{\mathrm{cr}}}{P_{\mathrm{cr}}}\right)^{3/2}\right).
$$

## Depends on

- [Planar Euler elastica pendulum equation](planar-euler-elastica-equation.md)
- [Pinned buckling mode](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/pinned-mode.md)
- [Pinned-column energy is positive below the critical load](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/quadratic-energy-pos-of-lt.md)

## Proof depends on

- [Planar Euler elastica pendulum equation](planar-euler-elastica-equation.md)
- [Pinned buckling mode](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/pinned-mode.md)
- [Pinned-column energy is positive below the critical load](../../column-buckling/column-buckling-explicit-eigenpairs-and-the-pinn/quadratic-energy-pos-of-lt.md)

## Sources

- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 4, Sections 4.3–4.4, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Section 3.4, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
