# Reading lengths from a pair of parameters

For a smooth rank-two patch $X$, the induced metric in its parameters is the Gram matrix $g_X=(DX)^T DX$. It pairs parameter velocities by the ambient dot product of their images. In particular the squared speed of a path with parameter velocity $v$ is $v^Tg_Xv$, including for paths running diagonally across the parameter grid.

## Expansion

- Write $E=X_u\cdot X_u$, $F=X_u\cdot X_v$, $G=X_v\cdot X_v$. The squared speed for parameter velocity $(a,b)$ is $Ea^2+2Fab+Gb^2$. The matrix $g_X=(DX)^T DX$ of this form is positive definite exactly at parameters of rank two.
- For a $C^1$ path $q$ on a compact interval in the chart domain, the length of $X\circ q$ is the integral of $\sqrt{q'{}^T g_X(q)q'}$. A patch preserves the Euclidean lengths of **all** such parameter paths exactly when $g_X=I$ everywhere; checking the two coordinate speeds misses the mixed term.
- For a smooth change of coordinates $\phi$, the matrix for $X\circ\phi$ at $s$ is $D\phi(s)^T g_X(\phi(s))D\phi(s)$. Thus the calculated length belongs to the path, not to its coordinate description.
- On a unit sphere patch in colatitude $0<\theta<\pi$ and longitude in an open interval of length $2\pi$, the squared line element is $d\theta^2+\sin^2\theta\,d\lambda^2$. The factor vanishes at the excluded poles, not at any point of this chart.
- In meridian and angle coordinates for a surface of revolution with regular profile $(r(t),z(t))$, $r>0$, the squared line element is $(r'^2+z'^2)\,dt^2+r^2\,d\lambda^2$. Orthogonality does not make the parallel direction a unit vector.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [Where surface coordinates break down](coordinates-and-singular-images.md)
- [Pointwise formula for a metric in coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, I, 9 October 2025, [§14.2, pp. 411–415; Problem 14.3, p. 418](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=411).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§2.1, equations (2.5)–(2.7) and Example 2.8, pp. 86–87](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=94).
- F. Paulin, *Introduction topologique à la géométrie*, Orsay, 2025–2026, [§8.2.2, pp. 313–315, and §8.4.1, pp. 326–327](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=313).
