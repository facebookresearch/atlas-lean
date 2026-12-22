# The convex hull has measure equal to simplex volume

Let $S$ be a simplex with affinely independent vertices $p_0,\ldots,p_n$, $n\ge 0$, in an affine space over a real inner product space. Use the distance induced by the norm and the Borel $\sigma$-algebra on the affine space. Let $K$ be the convex hull of the vertices, including its boundary, and $\mu^n$ the $n$-dimensional Euclidean Hausdorff measure. Then

$$
\operatorname{vol}(S)=\operatorname{toReal}\bigl(\mu^n(K)\bigr).
$$

The left side is the recursively defined volume. On the right, $\operatorname{toReal}$ reads a finite measure value as a real number and sends infinity to zero. The formula includes a one-point simplex.

Source: Mathlib, [Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/MeasureSimplex.lean#L121 "Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior").
