# Regular heights and exceptional plane slices

For a smooth boundaryless surface in three-space and a fixed unit direction, almost every plane perpendicular to that direction cuts the surface transversely or misses it. A critical slice need not be a curve: even a proper smooth graph can meet a plane in an arbitrarily prescribed nonempty closed subset of that plane.

## Expansion

- For a fixed unit vector $e$, the height $s\mapsto e\cdot s$ is critical at $p$ precisely when $e$ is perpendicular to both chart velocities. Otherwise its level is locally a smooth curve whose tangent direction lies in both the cutting plane and the column plane of the chart.
- For a smooth real function on a smooth surface with a countable atlas, almost every level is empty or consists of smooth one-dimensional components. Applied to height, this gives regular slices by arbitrarily small parallel displacements of any plane.
- On the ring torus with major radius two and minor radius one about the $z$-axis, slicing by $x=c$ has critical heights $-3,-1,1,3$. The extreme slices are single points; at either inner critical height two arcs cross. The regular slices have two components for $|c|<1$, one for $1<|c|<3$, and none for $|c|>3$. Each nonempty regular component is a smooth simple closed curve, not necessarily a round circle.
- Every closed subset $K$ of the horizontal plane occurs as the entire horizontal slice of a proper smooth graph on that plane: apply the smooth prescribed-zero-set theorem on the plane to obtain a nonnegative height vanishing exactly on $K$, then take its entire graph. At points of $K$ the height differential vanishes; for $K=\varnothing$ the slice is empty and zero is a regular value.

## Depends on

- [First-order contact and differentiation along a sheet](contact-and-velocity.md)
- [Where surface coordinates break down](coordinates-and-singular-images.md)

## Proof depends on

- [Sard's theorem for maps into Euclidean space](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md)
- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§9G, Lemma 9.13, Exercise 9.14, Corollary 9.15, pp. 89–90; hint on p. 195](https://arxiv.org/pdf/2012.11814v7#page=89).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercise E.24, p. 40 (height on the ring torus)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=40).
- For the nonnegative height with prescribed nonzero set, Mathlib, [`IsOpen.exists_contDiff_support_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean#L81-L84).
