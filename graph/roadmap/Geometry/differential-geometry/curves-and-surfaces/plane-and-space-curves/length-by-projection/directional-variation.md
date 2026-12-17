# Length seen from a random direction

A shadow that moves out and back along the same segment travels twice its span. Keep the order of the points of a continuous path $c:[a,b]\to\mathbb R^d$ and measure its length $L(c)$ by variation, allowing $+\infty$. The mean length of a moving shadow determines $L(c)$; the conversion factor depends both on the dimension and on whether the shadow falls on a line or a plane.

## Expansion

- For a unit direction $u$, let $h_u(t)=u\cdot c(t)$. The length of the line projection $t\mapsto h_u(t)u$ is the variation of $h_u$, not the length of its range.
- Write $\mathbb E_u$ for integration against $d\theta/(2\pi)$ on $S^1$ or $dA/(4\pi)$ on $S^2$. For a unit segment in the plane the mean line shadow has length $2/\pi$; for a unit segment in space the mean line and plane shadows have lengths $1/2$ and $\pi/4$, respectively. In space the height of a uniform direction along the segment is uniform on $[-1,1]$.
- In the plane, $L(c)=(\pi/2)\mathbb E_u L(h_u)$. The equality is one of extended nonnegative numbers: for a path of infinite length the mean variation is infinite.
- In three-space, $L(c)=2\mathbb E_u L(h_u)$ and $L(c)=(4/\pi)\mathbb E_u L(c-h_u u)$, with $u$ the plane normal in the second formula. Both averages concern the whole parametrised path.
- For nested subdivisions of $[a,b]$ with mesh tending to zero, the sums of successive chord lengths increase to $L(c)$, and the projected sums increase to the corresponding projected lengths. Thus the segment identities pass from polygonal paths to continuous ones by monotone convergence, without cancellation at infinite length.

## Depends on

- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Normalized surface area on $S^2$](../../../../discrete-geometry/part-04/spherical-cap-discrepancy/normalized-area.md)

## Proof depends on

- [Monotone convergence theorem with suprema](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2F, Theorem 2.17 and Advanced Exercise 2.19(a,b), pp. 21–23; segment averages in the solution to 2.19, p. 187.
