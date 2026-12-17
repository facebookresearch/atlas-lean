# Recognising a sheet in a subset of space

A subset of three-space is a smooth embedded surface near a point precisely when it is locally a smooth graph in suitable Cartesian coordinates, or equivalently the image of a rank-two chart filling a neighbourhood in the subspace topology. Full rank alone describes only a branch; it does not exclude a second sheet accumulating there.

## Expansion

- For a smooth $X:U\to\mathbb R^3$ on an open set $U\subset\mathbb R^2$, show that rank two at a parameter is equivalent to a nonzero Jacobian determinant for some pair of coordinate functions. Use that pair as smooth coordinates on a sufficiently small parameter disc to put the branch in graph form.
- Prove the converse to the graph-chart construction: if a smooth rank-two parametrization with continuous inverse maps onto the intersection of the subset with an ambient open neighborhood of $p$, show that a smaller ambient neighborhood cuts out exactly a smooth graph after permuting Cartesian axes. Explain why shrinking the parameter domain still gives a neighborhood in the subset.
- For the implicit description, use a nonzero partial derivative of $h$ at $p$ to solve $h=c$ for the corresponding coordinate. In the opposite direction, exhibit $h(x,y,z)=z-g(x,y)$ as a defining function for the graph, with level $c=0$ and nonvanishing gradient. Account for empty and disconnected regular levels, and show that each nonempty connected component is a surface under the connected-surface convention.
- Verify that $(t,s)\mapsto(\sin t,\sin(2t),s)$ for $-\pi/2<t<\pi$ and $s\in\mathbb R$ is injective and has rank two everywhere. Show that the branch with $t\to\pi$ approaches the line parametrized by $t=0$ in a different tangent direction, so the image is not an embedded surface there.
- For a surface with the subspace topology, prove that the inclusion is proper, meaning that inverse images of compact sets are compact, exactly when the surface is closed in $\mathbb R^3$. An entire smooth graph is proper, whereas an open disc in a plane is not. For a connected surface without boundary, show that compactness implies properness and that the converse fails for a plane.

## Depends on


- [Local defining function](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [Injective differential gives an immersion](../../../differentiable-manifolds/differential-topology/immersions/immersion-at-of-injective-mfderiv.md)
- [Regular level sets are locally graphs](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [Regular level sets are locally parametrized by immersions](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-parametrization.md)
- [Smooth regular surface chart](is-surface-chart.md)

## Proof depends on


- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Coordinate projection is the inverse chart on a smooth graph](smooth-graph-projection-chart.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§8A–F, pp. 76–79, especially Exercise 8.5](https://arxiv.org/pdf/2012.11814v7#page=76).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§1.1.3, Theorem 1.10, pp. 6–8](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=14).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [§2.2, Theorem 2.5, pp. 11–12](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=11).
- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§§6.1–2, pp. 75–85](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=81).
