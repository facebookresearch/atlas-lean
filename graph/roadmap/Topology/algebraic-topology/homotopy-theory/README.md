# Homotopy theory

Homotopy of maps and spaces: paths and path homotopy, homotopy equivalences, contractible and locally contractible spaces, the fundamental group and groupoid, covering spaces and deck transformations, fibre bundles and topological vector bundles, CW complexes, higher and relative homotopy groups with their exact sequences, homotopy groups of spheres, H-spaces and Hopf invariant one, spectra and stable equivalence, and deforming families of maps to be adapted to an open cover; simplicial methods are in Simplicial homotopy theory and model categories in Model categories and homotopical algebra.

- [Paths and path homotopies](paths-and-path-homotopies/README.md)
- [Homotopy lifting for covering spaces](homotopy-lifting-for-covering-spaces/README.md)
- [Simply connected spaces](simply-connected-spaces/README.md)
- [Contractibility and local contractibility](contractibility-and-local-contractibility/README.md)
- [Bing's house with two rooms](bing-s-house-with-two-rooms/README.md)
- [Cones and suspensions](cones-and-suspensions/README.md)
- [Higher homotopy groups](higher-homotopy-groups/README.md)
- [Homotopy groups of spheres](homotopy-groups-of-spheres/README.md)
- [Adapting families of maps to open covers](adapting-families-of-maps-to-open-covers/README.md)
- [Adams' theorem on spheres that are H-spaces](h-space-sphere-iff.md)
- [Eilenberg–MacLane space](is-eilenberg-maclane-space.md)
- [Stable equivalence: a map of sequential spectra inducing isomorphisms on all homotopy groups π_k, k ∈ Z](stable-equivalence-spectra.md)
- [The fundamental groupoid](fundamental-groupoid.md)
- [Coverings of the Hawaiian earring](coverings-of-the-hawaiian-earring/README.md)

## Sources

- For the covering-space example linked above, see [the standing hypotheses for the classical universal-cover construction](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#standing-hypotheses-and-basepoint-policy).

## CW complexes and fibrations

- [CW complexes](cw-complex.md)
- [Cellular maps between CW complexes](cellular-map.md)
- [Products of CW complexes](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/products-of-cw-complexes.md)
- [Cofibrations and homotopy extension](cofibration.md)
- [A CW subcomplex is a cofibration](cw-pair-cofibration.md)
- [Serre fibrations](serre-fibration.md)

## The shrinking circles and the countable wedge

Attach countably many loops to one vertex as a [CW complex](cw-complex.md). The result is the wedge $W$: take a disjoint union of circles and identify their basepoints. A set is open in $W$ exactly when its trace on each circle is open. Thus a neighbourhood of the vertex may choose a small arc in each circle without containing any whole circle.

In the plane, let $H$ be the union of the circles with centres $(1/n,0)$ and radii $1/n$, for $n\geq 1$. They meet at the origin. In this *Hawaiian earring*, a set is a neighbourhood of the origin exactly when it contains all but finitely many circles and a neighbourhood of the origin in each remaining circle. Indeed, a ball of radius $r>0$ contains every circle with $2/n<r$; conversely, finitely many arc conditions can be met by one sufficiently small ball.

Consequently $H$ is compact: one member of an open cover contains the origin and all but finitely many circles, and the remaining circles are compact. In $W$, choose one point other than the vertex on each circle. Their set is closed because its complement has open trace on every circle. It is discrete because an open arc avoiding the vertex is open in $W$ and isolates the chosen point on its circle. This infinite closed discrete subspace is not compact (its singletons have no finite subcover), so $W$ is not compact. Thus $H$ and $W$ are not homeomorphic.

Sources: [Frédéric Paulin, *Topologie, analyse et calcul différentiel*, E.92, pp. 281–282; solution, pp. 295–296](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=295); [Allen Hatcher, *Algebraic Topology*, Example 1.25, p. 49](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=58).

- [Serre fibrations](serre-fibrations/README.md)
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](cellular-approximation-theorem.md)
- [For a CW pair $(X, A)$ with $A$ contractible, the quotient map $X \to X/A$ is a homotopy equivalence](cw-collapse-contractible-subcomplex-homotopy-equivalence.md)
- [Quotient $X/A$ of a CW complex $X$ by a subcomplex $A$: a CW complex whose cells are the cells of $X - A$ together with one $0$-cell, the image of $A$](cw-quotient-by-subcomplex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](cw-subcomplex.md)
- [Homotopy of continuous maps](homotopy.md)
- [Homotopy relative to a subspace](homotopy-relative-to-a-subspace.md)
- [Mapping cylinders](mapping-cylinders/README.md)
