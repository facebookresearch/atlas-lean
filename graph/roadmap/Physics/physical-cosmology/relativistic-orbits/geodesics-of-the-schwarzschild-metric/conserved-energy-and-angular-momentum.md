# Conserved energy and angular momentum along Schwarzschild geodesics

Along every affinely parametrized geodesic of the Schwarzschild exterior, $E = (1-2M/r)\,dt/d\lambda$ and $L_z = r^2\sin^2\theta\,d\varphi/d\lambda$ are constant; on the equatorial plane $L_z = r^2\,d\varphi/d\lambda$.

Work in geometric units with $M>0$ on the exterior region $r>2M$ of the [Schwarzschild metric](../../black-holes/schwarzschild-metric.md), in the coordinates $(t,r,\theta,\varphi)$ of that page. Let $\lambda\mapsto\gamma(\lambda)$ be a geodesic with affine parameter $\lambda$, timelike, null or spacelike, write dots for $d/d\lambda$, and suppose $\gamma$ stays in the chart ($0<\theta<\pi$). Then

$$E = \Big(1-\frac{2M}{r}\Big)\dot t,\qquad L_z = r^2\sin^2\theta\,\dot\varphi$$

are constant along $\gamma$. They are $-g(\partial_t,\dot\gamma)$ and $g(\partial_\varphi,\dot\gamma)$ for the Killing fields $\partial_t$ and $\partial_\varphi$. In particular, if $\gamma$ lies in the plane $\theta = \pi/2$, then $L = r^2\dot\varphi$ is constant.

## Depends on

- [Schwarzschild metric](../../black-holes/schwarzschild-metric.md)

## Proof depends on

- [Schwarzschild metric](../../black-holes/schwarzschild-metric.md): $\partial_t$ is a Killing field and the rotations act by isometries, so $\partial_\varphi$ is a Killing field

## Expansion

For a Killing field $K$ and a geodesic, $\frac{d}{d\lambda}g(K,\dot\gamma) = g(\nabla_{\dot\gamma}K,\dot\gamma) + g(K,\nabla_{\dot\gamma}\dot\gamma)$; the first term vanishes by the antisymmetry of $\nabla K$ (Killing's equation) and the second by the geodesic equation. Equivalently, the Lagrangian $\tfrac12 g(\dot\gamma,\dot\gamma)$ does not depend on $t$ or $\varphi$, so the Euler–Lagrange equations for $t$ and $\varphi$ say that the conjugate momenta $-E$ and $L_z$ are constant. With $K_\mu = (-(1-2M/r),0,0,0)$ and $L_\mu = (0,0,0,r^2\sin^2\theta)$ the two contractions are the displayed expressions.

## Sources

- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, pp. 173–174, Eqs. (7.38) and (7.41)–(7.44): the constant of motion of a Killing vector along a geodesic, the Killing vectors $\partial_t$ and $\partial_\varphi$ in components, and the conserved $E$ and $L$ on the equatorial plane.
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: static, spherically symmetric black holes, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), p. 4 of the arXiv version, Eqs. (7)–(9): the Lagrangian of a static spherically symmetric metric on the equatorial plane is independent of $t$ and $\varphi$, giving the constants $E$ and $L$, [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
