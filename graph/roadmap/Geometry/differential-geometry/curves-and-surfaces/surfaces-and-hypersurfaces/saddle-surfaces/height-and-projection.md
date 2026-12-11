# Height and projection of entire strictly saddle graphs

A smooth graph over the whole plane is complete for its induced distance: an intrinsically Cauchy sequence is Euclidean Cauchy, its limit is on the closed graph, and intrinsic distance induces the surface topology. If the graph also has negative Gaussian curvature everywhere, it cannot stay between two fixed heights. This is Bernstein’s height theorem for strictly saddle graphs; it makes no zero-mean-curvature assumption.

## Expansion

- A nonempty properly embedded smooth strictly saddle surface with boundary in a plane cannot stay within a fixed finite distance of a line in that plane. To reduce to the one-sided obstruction, choose a point off the boundary plane and cut towards it at a nearby regular parallel plane. The closed piece beyond the cut is proper, with boundary in the new plane, and still lies in a tube about the translated line.
- For smooth $f:\mathbb R^2\to\mathbb R$ whose graph has $K<0$ everywhere, $|f|$ is unbounded. In fact the graph fits in no slab of finite width: a vertical slab misses points of its projection; for any other slab, subtracting an affine height makes the bounding planes horizontal. This shear leaves the height Hessian unchanged, so its determinant, and hence the sign of $K$, remains negative.
- One-sided bounds are possible: $f(x,y)=\exp(x-y^2)$ is positive on the entire plane, while its Hessian has determinant $-2f^2<0$. If strict negativity is dropped, even two-sided bounds are possible: $z=\sin x$ has straight generators parallel to the $y$-axis and $K=0$ throughout.
- A properly embedded noncompact strictly saddle surface without boundary can fit in a slab if it is not an entire height graph. For instance rotate the radius $r=(1-z^2)^{-1}$ for $-1<z<1$ about the vertical axis. The radius is strictly convex with positive second derivative and tends to infinity at both ends; the surface is strictly saddle, proper and confined to $|z|<1$.
- Let a smooth strictly saddle sheet without boundary be homeomorphic to the plane. Suppose orthogonal projection to a fixed plane is proper and, above the complement of a closed disc in that plane, the sheet is the graph of one smooth function on the entire complement. Then the sheet is a smooth graph over the whole plane.

For the last assertion, a vertical tangent plane would cut the sheet in four branches at the contact. In that plane all other points of the section are regular arcs or transverse crossings. Cut the section off over a sufficiently large concentric disc. Properness makes this a compact graph: crossings are isolated, and the only endpoints are the two transverse cuts in the graphical exterior. There is no cycle. A simple cycle would bound a compact disc in the sheet, on which signed height from the vertical plane vanishes on the boundary. A nonzero interior extremum is impossible, since every critical point of this height is a saddle; the disc cannot lie in the plane either. A finite forest with only two endpoints has no vertex of degree four. Thus projection has no critical point. A proper local diffeomorphism onto the plane is a covering (its nonempty image is both open and closed); the exterior has just one sheet, so the covering has one sheet everywhere.

## Depends on

- [Tangent-plane crossings of a strictly saddle sheet](asymptotic-directions.md)
- [Convex hull containment for compact pieces](boundary-bounds.md)

## Proof depends on

- [Regular heights and exceptional plane slices](../smooth-embedded-surface-patches/slicing-by-planes.md)
- [First-order contact and differentiation along a sheet](../smooth-embedded-surface-patches/contact-and-velocity.md)

- [Regular values for smooth height functions in charts](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-euclidean-open.md)
- [Local graphs at regular levels](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §§13C–D, theorem 13.13, exercises 13.14–13.16 and lemma 13.17, pp. 113–116; hints p. 199. The projection assertion here uses the plane topology and a full graphical exterior in the slice argument of 13.16. For regular cuts and the rotational example see §9G, p. 89, and exercises 11.7 and 13.1, pp. 100 and 110.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, lemma 8.13 and its proof, p. 342 (induced distance and surface topology).
