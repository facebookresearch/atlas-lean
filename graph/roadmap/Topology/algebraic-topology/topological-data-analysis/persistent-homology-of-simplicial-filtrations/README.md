# Persistent homology of simplicial filtrations

The homology of a finite simplicial complex can be computed by linear algebra. Choosing an orientation of each simplex gives bases of the simplicial chain groups, and the faces of the simplices determine the [boundary matrices](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/boundary-matrix.md). Kernels modulo images give the homology; over a field, row reduction gives the Betti numbers, as for the [reduced rational Betti numbers](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/reduced-betti.md) of a finite complex. The chains below have coefficients in the field with two elements, so signs in the boundary are immaterial.

A finite point cloud in a metric space is discrete as a subspace, but the distances between its points carry geometric information. A filtration built from these distances, such as the Vietoris–Rips filtration, comes with maps between the homology groups of its stages, and persistent homology keeps these maps, not just a Betti number at each scale.

## Rips

- [Vietoris–Rips complex of a dissimilarity](dissimilarity-rips.md)
- [Vietoris–Rips complexes of a dissimilarity are nested](dissimilarity-rips-mono.md)
- [Vietoris–Rips filtration](rips-filtration.md)

## Chains

- [Chains with coefficients in `ℤ₂`](chains.md)
- [Boundary map over `ℤ₂`](boundary.md)
- [The boundary of a boundary vanishes](boundary-boundary.md)
- [Cycles](cycles.md)
- [Boundaries](boundaries.md)
- [Boundaries are cycles](boundaries-le-cycles.md)
- [Betti number over `ℤ₂`](betti.md)
- [Persistent homology group over `ℤ₂`](persistent-homology.md)
- [Number of bars of a barcode](bar-multiplicity.md)
- [Barcode of a filtration](barcode.md)
- [Persistent Betti numbers are read off the barcode](barcode-rank-barcode.md)
- [Betti numbers count the bars containing a filtration value](betti-eq-barcode-rank.md)
