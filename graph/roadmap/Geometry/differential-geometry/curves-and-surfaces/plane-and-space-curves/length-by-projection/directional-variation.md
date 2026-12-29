# Length seen from a random direction

A shadow that moves out and back along the same segment travels twice its span. Keep the order of the points of a continuous path $c:[a,b]\to\mathbb R^d$ and measure its length $L(c)$ by variation, allowing $+\infty$. The mean length of a moving shadow determines $L(c)$; the conversion factor depends both on the dimension and on whether the shadow falls on a line or a plane.

## Expansion

- For a unit direction $u$, put $h_u(t)=u\cdot c(t)$. Show that the length of $P_uc$, the path $t\mapsto h_u(t)u$, equals the total variation $L(h_u)$ of the scalar function, allowing $+\infty$. This measures the traversal, not the length of the range of $h_u$.
- Let $\mathbb E_u$ denote integration against $d\theta/(2\pi)$ on $S^1$ or $dA/(4\pi)$ on $S^2$. The unit-segment means are $2/\pi$ for planar line projections, $1/2$ for spatial line projections, and $\pi/4$ for spatial plane projections. Establish the remaining spherical height law: for any fixed unit segment direction $v\in\mathbb R^3$, the scalar $u\cdot v$ is uniform on $[-1,1]$ under normalized surface area.
- For a continuous plane path, establish $L(c)=(\pi/2)\mathbb E_u L(h_u)$ as an equality of extended nonnegative numbers, including that the mean variation is infinite when $L(c)=+\infty$.
- For a continuous space path, establish $L(c)=2\mathbb E_u L(h_u)$ and $L(c)=(4/\pi)\mathbb E_u L(c-h_u u)$ in the same extended sense. In the second formula $u$ is the plane normal. Both averages measure the entire parametrized traversal.
- For nested finite subdivisions of $[a,b]$ containing both endpoints and with largest subinterval length tending to zero, show that the sums of successive chord lengths increase to $L(c)$. Show the corresponding increase to the projected lengths for each fixed direction, for both kinds of projection used above. Apply the segment averages to the finite sums, then use monotone convergence to pass from polygonal to continuous paths without subtracting infinite lengths.

## Depends on


- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Normalized surface area on $S^2$](../../../../discrete-geometry/part-04/spherical-cap-discrepancy/normalized-area.md)
- [Orthogonal line projection of a path](line-projected-path.md)

## Proof depends on


- [Monotone convergence theorem with suprema](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Mean line projection of a planar unit segment](planar-segment-line-average.md)
- [Mean line projection of a spatial unit segment](spatial-segment-line-average.md)
- [Mean plane projection of a spatial unit segment](spatial-segment-plane-average.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2F, Theorem 2.17 and Advanced Exercise 2.19(a,b), pp. 21–23; segment averages in the solution to 2.19, p. 187.
