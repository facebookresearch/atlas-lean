# Reading lengths from a pair of parameters

For a smooth rank-two patch $X$, the induced metric in its parameters is the Gram matrix $g_X=(DX)^T DX$. It pairs parameter velocities by the ambient dot product of their images. In particular the squared speed of a path with parameter velocity $v$ is $v^Tg_Xv$, including for paths running diagonally across the parameter grid.

## Expansion

- Complete the pointwise rank criterion: if $DX(p)^T DX(p)$ is positive definite at a parameter $p$, then $DX(p)$ has rank two.
- Establish that $X$ preserves the Euclidean lengths of all $C^1$ parameter paths on compact intervals if and only if $g_X=I_2$ everywhere. Unit speeds in the two coordinate directions test the diagonal entries but do not determine $F=X_u\cdot X_v$.
- For a smooth coordinate change $\phi$, establish $g_{X\circ\phi}(s)=D\phi(s)^Tg_X(\phi(s))D\phi(s)$ and show that the same surface path has the same calculated length in either chart.
- Compute the unit sphere’s squared line element $d\theta^2+\sin^2\theta\,d\lambda^2$ for colatitude $0<\theta<\pi$ and longitude $\lambda$ in an open interval of length $2\pi$. The longitude coefficient is positive throughout the chart and vanishes at the excluded poles.
- For a surface of revolution with a regular profile $(r(t),z(t))$ and $r(t)>0$, compute the squared line element $(r'(t)^2+z'(t)^2)\,dt^2+r(t)^2\,d\lambda^2$. The meridian and parallel directions are orthogonal, but the parallel coordinate velocity has norm $r(t)$.

## Depends on


- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [Where surface coordinates break down](coordinates-and-singular-images.md)
- [Pointwise formula for a metric in coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Smooth regular surface chart](is-surface-chart.md)

## Proof depends on

- [Squared speed in surface coordinates](surface-chart-squared-speed.md)
- [A regular surface chart has a positive definite Gram matrix](regular-chart-gram-positive.md)
- [Curve length in surface coordinates](surface-chart-curve-length.md)

## Sources

- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, I, 9 October 2025, [§14.2, pp. 411–415; Problem 14.3, p. 418](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=411).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§2.1, equations (2.5)–(2.7) and Example 2.8, pp. 86–87](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=94).
- F. Paulin, *Introduction topologique à la géométrie*, Orsay, 2025–2026, [§8.2.2, pp. 313–315, and §8.4.1, pp. 326–327](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=313).
