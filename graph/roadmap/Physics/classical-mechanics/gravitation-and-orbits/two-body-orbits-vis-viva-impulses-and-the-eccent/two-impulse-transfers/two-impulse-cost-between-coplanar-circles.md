# Two-impulse cost between coplanar circles

Let $\mu>0$. Fix two circular orbits of radii $0<r_1<r_2$ about the same attracting centre, in the same plane and with the same direction of rotation. At a point $p$ of circle $i$, let $u_i(p)$ be the tangent vector in that direction of length $\sqrt{\mu/r_i}$.

A **coplanar two-impulse transfer** consists of a collision-free planar Kepler arc $q$ with velocity $v$ and gravitational parameter $\mu$ on an interval $[t_1,t_2]$, $t_1<t_2$, with $p_i=q(t_i)$ on circle $i$. The points and flight time are free. At departure the velocity jumps from $u_1(p_1)$ to $v(t_1)$, and at arrival from $v(t_2)$ to $u_2(p_2)$. The velocities at the endpoints of the arc are those of the unforced coast, not derivatives across the jumps.

Its **cost** is the sum of the lengths of the two changes, in the Euclidean metric:

$$
\Delta v=\|v(t_1)-u_1(p_1)\|+\|u_2(p_2)-v(t_2)\|.
$$

## Depends on

- [Premises of a circular orbit of radius R in the orbit plane](../is-circular-orbit.md)
- [Premises of a planar Kepler arc on a time interval](../is-planar-kepler-arc.md)
- [Magnitude of the impulse between two velocities](../impulse-magnitude.md): identify the plane with a coordinate plane in three dimensions.

## Proof depends on

None

## Sources

- L. Xie, Y. Zhang and J. Xu, [*Hohmann Transfer via Constrained Optimization*](https://arxiv.org/pdf/1712.01512v1#page=3), arXiv:1712.01512v1, published in *Frontiers of Information Technology & Electronic Engineering* 19 (2018), 1444–1458, §II, pp. 3–5, (1)–(7), for the coplanar model, endpoint velocities and cost, and §III.A, (31), p. 9, for the coast dynamics.
- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, §1, p. 1, and §3, pp. 4–5, (17)–(18) and the following cost definition, for free time, free orbital phases and the sum of impulse magnitudes.
