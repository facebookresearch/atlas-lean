# Volume of a simplex as a determinant

Let $n \ge 1$ and let
$p_0, p_1, \dots, p_n \in \mathbb{R}^n$ be any $n + 1$ points. Then the Lebesgue measure of their
convex hull is
$\operatorname{vol}(\operatorname{conv}\{p_0, \dots, p_n\}) =
\frac{1}{n!} \lvert \det [p_1 - p_0, \dots, p_n - p_0] \rvert$, where the matrix has the column
vectors $p_i - p_0$. Both sides vanish exactly when the points are affinely dependent, so the
formula needs no nondegeneracy hypothesis.

This combines `volume_convexHull_fin_succ_eq_det` and `volume_convexHull_fin_succ_eq_zero_iff`.

## Remarks

For $n = 2$, see [Determinant formula for the area of a triangle](../../../../MeasureTheory/lebesgue-measure/volumes-of-polytopes/triangle/to-real-volume-convex-hull-triangle.md).

## Sources

- [Wikipedia, *Simplex* (revision 1386848390, 21 November 2026, section "Volume")](<https://en.wikipedia.org/w/index.php?title=Simplex&oldid=1386848390>) gives the edge determinant formula for a simplex and the volume $1/n!$ of a simplex along a coordinate path in the unit cube.
- [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (20 April 2010, §41.6, proof of Theorem 34.5, p. 364)](<https://www.math.ucla.edu/~pak/geompol8.pdf>) uses homogeneous vertex coordinates. Here the formula uses the absolute determinant. The degenerate case and both vanishing criteria are proved here.
