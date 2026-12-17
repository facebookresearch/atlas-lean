# Supporting directions and total Gaussian curvature

For a convex surface, a supporting plane converts a normal direction into global information about the solid. For a smooth strictly convex boundary of positive Gaussian curvature, this determines which part of the unit sphere the outward normal visits and how many times it visits it. Integrals below use the induced area on the surface and ordinary spherical area on the unit sphere.

## Expansion

- Prove that if a smooth surface $\Sigma \subset \mathbb{R}^3$ has everywhere nonvanishing Gaussian curvature and injective spherical map $\nu \colon \Sigma \to S^2$, then $\iint_\Sigma |K|\, dA = \operatorname{area}(\nu(\Sigma))$ (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 10D, Corollary 10.7, p. 96).
- Prove that on a smooth strictly convex boundary $\Sigma \subset \mathbb{R}^3$ with positive Gaussian curvature, the outward unit normal map $\nu \colon \Sigma \to S^2$ is injective (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12D, Exercise 12.20, p. 109 and p. 198).
- Prove that on a compact smooth convex boundary $\Sigma \subset \mathbb{R}^3$ with positive Gaussian curvature, the outward unit normal map $\nu \colon \Sigma \to S^2$ is a bijection onto $S^2$ (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12D, Exercise 12.20(a), p. 109 and p. 198).
- Prove that on a compact smooth convex boundary $\Sigma \subset \mathbb{R}^3$ with positive Gaussian curvature, $\iint_\Sigma K\, dA = 4\pi$ (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12D, Exercise 12.20(a), p. 109 and p. 198).
- Prove that on a proper connected noncompact smooth convex boundary $\Sigma \subset \mathbb{R}^3$ with positive Gaussian curvature, the outward unit normal map $\nu \colon \Sigma \to S^2$ maps $\Sigma$ bijectively into a hemisphere (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12D, Exercise 12.20(b), p. 109 and p. 198).
- Prove that on a proper connected noncompact smooth convex boundary $\Sigma \subset \mathbb{R}^3$ with positive Gaussian curvature, $\iint_\Sigma K\, dA \le 2\pi$ (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12D, Exercise 12.20(b), p. 109 and p. 198).

- Fix a smooth convex boundary and use its outward unit normal. Two distinct points with the same normal have the same supporting-plane equation: both maximise the same linear function over the solid. Their joining segment then lies in the boundary. This proves injectivity of the normal map when the solid is strictly convex; local existence of normals alone would not do so.
- On a compact smooth convex boundary with $K>0$, every direction is realised because its linear height has a maximum. Strict convexity gives uniqueness, and the nonzero determinant of the differential makes the outward normal a diffeomorphism onto $S^2$. This is a statement about **signed unit vectors** and their multiplicities, not just surjectivity onto unoriented lines.
- Consequently the integral of $K$ over that compact surface is $4\pi$: the positive area factor of the normal map is integrated over a single covering of the unit sphere. No Euler-characteristic formula for arbitrary closed surfaces is needed for this argument.
- On a proper connected noncompact smooth convex boundary with $K>0$, the outward normal is instead one-to-one onto an open subset of a hemisphere. In the height-graph coordinates given by a recession ray it has strictly negative component in the upward direction. Integrating over its image gives $\int K\,dA\leq2\pi$, not necessarily equality. For example the graph $z=\sqrt{1+x^2+y^2}$ has gradient of norm less than one, so its normals omit part of the hemisphere.
- Enclosure gives curvature comparisons in the opposite direction from an enclosing ball: if the bounded side of a connected smooth closed surface contains a planar unit circle, then $K\leq1$ at some point on the surface. In the contradiction case $K>1$ everywhere, global convexity permits comparison with a supporting spherical cap.
- If a compact smooth convex boundary has **ambient** diameter at least $\pi$, then $K\leq1$ somewhere. The comparison uses a segment of length $\pi$ in the solid and a rotational barrier, not an assumption about the intrinsic diameter. The two tests concern existence of a point; neither is an upper bound on $K$ at every point.

## Depends on

- [Convexity from the geometry of the boundary](convex-side.md)
- [Radial parameters and recession directions](rays-and-graphs.md)
- [The geometric tangent restriction of the level-set second form](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Area as Riemannian volume in dimension two](../../../differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§10D, 12C–D: the normal map and its area factor pp.94–96; Exercises 12.12–12.13 and 12.20, pp.108–109 and semisolutions pp.197–198. The rotational comparison uses 11.10, p.101.
- [Robbin and Salamon, *Introduction to Differential Geometry*, 12 January 2011 manuscript](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §4.3.4, pp.187–189, for the determinant of the normal derivative; its local definition alone is not the global bijection.
