# Schwarzschild geodesics lie in a plane through the centre

A geodesic of the Schwarzschild exterior that starts tangent to the equatorial plane stays in it, and every geodesic is carried into the equatorial plane by a rotation of the spheres.

Work in geometric units with $M>0$ on the exterior region $r>2M$ of the [Schwarzschild metric](../../black-holes/schwarzschild-metric.md), in the coordinates $(t,r,\theta,\varphi)$ of that page. Let $\gamma$ be a geodesic, timelike, null or spacelike, defined on an interval $I$.

1. If at some $\lambda_0\in I$ the geodesic has $\theta = \pi/2$ and $d\theta/d\lambda = 0$, then $\theta = \pi/2$ on all of $I$.
2. There is a rotation $R$ of $S^2$, acting on the angular coordinates and fixing $t$ and $r$, such that $R\circ\gamma$ lies in the plane $\theta = \pi/2$. The map $R$ is an isometry of the exterior, so $R\circ\gamma$ is again a geodesic with the same affine parameter.

## Depends on

- [Schwarzschild metric](../../black-holes/schwarzschild-metric.md)

## Proof depends on

- [Schwarzschild metric](../../black-holes/schwarzschild-metric.md): the rotations and reflections of $S^2$ act by isometries

## Expansion

Part 1: the reflection $\theta\mapsto\pi-\theta$ is an isometry of $S^2$, and with $t$ and $r$ fixed an isometry of the exterior. It carries $\gamma$ to a geodesic with the same position and velocity at $\lambda_0$, because $\theta = \pi/2$ and $\dot\theta = 0$ there. By uniqueness of geodesics with given position and velocity the two agree on $I$, so $\theta = \pi-\theta$, that is $\theta = \pi/2$, on all of $I$. Part 2: at $\lambda_0$, view the angular position as a unit vector $n\in\mathbb R^3$ and the angular part of the velocity as a tangent vector $v\perp n$. Choose a rotation taking a plane through $0$ that contains $n$ and $v$ to the equatorial plane; apply part 1 to the rotated geodesic. Isometries map geodesics to geodesics.

## Sources

- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, pp. 172–173, Eqs. (7.33) and (7.36) (the Christoffel symbols of the Schwarzschild metric and the $\theta$ component of the geodesic equation) and Eq. (7.40) (the conserved direction of angular momentum puts the motion in a plane, which a rotation makes the equatorial plane).
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), p. 4 of the arXiv version, before Eq. (6): by spherical symmetry the geodesics lie in a plane, taken to be the equatorial plane, [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
