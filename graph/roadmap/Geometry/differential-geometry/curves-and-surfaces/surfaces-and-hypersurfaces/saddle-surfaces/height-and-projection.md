# Height and projection of entire strictly saddle graphs

A smooth graph over the whole plane is complete for its induced distance: an intrinsically Cauchy sequence is Euclidean Cauchy, its limit is on the closed graph, and intrinsic distance induces the surface topology. If the graph also has negative Gaussian curvature everywhere, it cannot stay between two fixed heights. This is Bernstein’s height theorem for strictly saddle graphs; it makes no zero-mean-curvature assumption.

## Expansion

- For the tube obstruction without a one-sided hypothesis, take a nonempty smooth properly embedded strictly saddle surface with boundary in a plane $P$ and lying at uniformly bounded distance from a line $L\subset P$. Choose a point off $P$ and a regular parallel cut between $P$ and that point, close to $P$. The portion in the closed half-space beyond the cut is nonempty and proper, has boundary in the cutting plane, and lies at uniformly bounded distance from the translate of $L$ into that plane. Rigid coordinates put this portion in the region of the one-sided tube obstruction.
- For a smooth entire graph with $K<0$, Bernstein’s theorem makes $|f|$ unbounded. To exclude an arbitrary slab of finite width, a slab bounded by vertical planes is incompatible with surjective horizontal projection. For any other slab, subtract an affine height to make its boundary planes horizontal. The height Hessian is unchanged, so its determinant and the sign of Gaussian curvature are unchanged.
- A one-sided bound is possible: the entire height $f(x,y)=\exp(x-y^2)$ is positive and has Hessian determinant $-2f^2$. Without strict negativity, the graph $z=\sin x$ has a two-sided bound and zero Gaussian curvature, with straight generators parallel to the $y$-axis.
- A slab can contain a properly embedded noncompact strictly saddle surface without boundary if the surface is not an entire height graph. Revolve the radius $r(z)=(1-z^2)^{-1}$ for $-1<z<1$ about the vertical axis. Its positive second derivative gives negative Gaussian curvature, and its divergence at both ends gives properness within the slab $|z|<1$.
- Let a smooth embedded strictly saddle sheet without boundary be homeomorphic to the plane. If orthogonal projection to a fixed plane is proper and the sheet over the entire complement of a closed disc is a single smooth graph, then the sheet is a smooth graph over the whole plane. To rule out a vertical tangent plane, intersect the sheet with that plane and truncate the section over a sufficiently large concentric disc. Properness gives a compact finite graph with regular arcs, isolated transverse crossings of degree four, and exactly two endpoints at the transverse cuts in the graphical exterior. A simple cycle would bound a compact disc in the sheet. Signed height from the slicing plane vanishes on its boundary; it cannot have a nonzero interior extremum, since every interior critical point of that height is a saddle. Nor can the disc lie in the slicing plane. The section is therefore a forest, and a finite forest with only two endpoints has no vertex of degree four. Thus projection has no critical points. Its image is nonempty, open by local invertibility, and closed by properness, so it is the whole plane. The proper local diffeomorphism is a covering, and the single sheet in the exterior makes it one-sheeted everywhere.

## Depends on

- [Tangent-plane crossings of a strictly saddle sheet](asymptotic-directions.md)
- [Convex hull containment for compact pieces](boundary-bounds.md)

## Proof depends on


- [Regular heights and exceptional plane slices](../smooth-embedded-surface-patches/slicing-by-planes.md)
- [First-order contact and differentiation along a sheet](../smooth-embedded-surface-patches/contact-and-velocity.md)

- [Regular values for smooth height functions in charts](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-euclidean-open.md)
- [Local graphs at regular levels](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [One-sided tube obstruction for strictly saddle surfaces](one-sided-saddle-tube-obstruction.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §§13C–D, theorem 13.13, exercises 13.14–13.16 and lemma 13.17, pp. 113–116; hints p. 199. The projection assertion here uses the plane topology and a full graphical exterior in the slice argument of 13.16. For regular cuts and the rotational example see §9G, p. 89, and exercises 11.7 and 13.1, pp. 100 and 110.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, lemma 8.13 and its proof, p. 342 (induced distance and surface topology).
