# Mean plane projection of a spatial unit segment

Let $p,q\in\mathbb R^3$ satisfy $\|q-p\|=1$, where $\|\cdot\|$ is the Euclidean norm, and let $c(t)=(1-t)p+tq$ for $t\in[0,1]$. On the unit sphere $S^2=\{u\in\mathbb R^3:\|u\|=1\}$, let $dA/(4\pi)$ denote normalized surface area. For each $u\in S^2$, the path $Q_u(t)=c(t)-(P_uc)(t)$ is the projection onto the plane through the origin perpendicular to $u$. The mean distance between its endpoints is

$$
\int_{S^2}\|Q_u(1)-Q_u(0)\|\,\frac{dA(u)}{4\pi}=\frac{\pi}{4}.
$$

## Depends on

- [Orthogonal line projection of a path](line-projected-path.md)
- [Normalized surface area on $S^2$](../../../../discrete-geometry/part-04/spherical-cap-discrepancy/normalized-area.md)

## Proof depends on

None.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (2025), Semisolutions, solution to Advanced Exercise 2.19, the integral for the plane-projection coefficient, p. 187.
