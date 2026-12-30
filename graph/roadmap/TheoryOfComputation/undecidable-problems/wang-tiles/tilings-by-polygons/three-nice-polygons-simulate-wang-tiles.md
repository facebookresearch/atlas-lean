# Three nice polygons simulate signed free Wang tiles

A computable map sends $n$ signed free Wang tiles to three nice polygons, a wheel, a staple and a shuriken, that tile the
plane exactly when the Wang tiles tile it by rotated copies.

**Theorem (Demaine and Langerman).** There is a computable map sending each finite collection of $n$
[signed free Wang tiles](signed-free-wang-tiles.md) to three [nice polygons](polygon-tilings-and-computable-polygons.md),
the *wheel*, the *staple* and the *shuriken*, such that, whether the polygons may be reflected or not, the three polygons
tile the plane exactly when the Wang tiles tile the plane by rotated copies, that is, by their images under rotations by
multiples of a right angle. The wheel depends on the Wang tiles, while the shuriken is determined by $n$ alone.

## Depends on

- [Signed free Wang tiles](signed-free-wang-tiles.md)
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md), for nice polygons, tilings and computable maps
- [The wheel, the staple and the shuriken built from signed free Wang tiles](wheel-staple-and-shuriken.md), the three polygons

## Proof depends on

- [A Wang tiling by rotated copies yields a tiling by the three polygons](wang-tilings-give-tilings-by-the-three-polygons.md), for one direction
- [Every tiling by the three polygons is a grid of wheels that encodes a Wang tiling](tilings-by-the-three-polygons-are-grids-of-wheels.md), for the other
- [Cosine of $\pi/2^{n+1}$ as a nested radical](../../../randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/cos-pi-over-two-pow.md), so that the edge lengths are radical expressions
- [Sine of $\pi/2^{n+2}$ as a nested radical](../../../randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/sin-pi-over-two-pow-succ.md), for the same step

## Expansion

A good expansion links a page, from a source that proves it, stating that the wheel, the staple and the shuriken are simple
polygons, that the edge lengths of the notches and of the staple, which the source gives only through its Figure 3, are
radical expressions, and that the map sending the Wang tiles to the three polygons is computable (Section 3.5, p. 39:9,
with Table 1 and Section 3.3).

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Theorem 3.6 and its proof from Lemmas 3.1 and 3.5 (Section 3.5, p. 39:9); the construction in Sections 3.1 to 3.4 with Figures 2 to 5, Table 1 and Lemmas 3.1 to 3.5 (pp. 39:4–39:9), and the caption of Figure 2 (p. 39:4) for the dependence of the wheel and the shuriken.
