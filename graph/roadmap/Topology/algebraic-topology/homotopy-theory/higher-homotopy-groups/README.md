# Higher homotopy groups

Fix a point $x$ in a topological space $X$ and any index set $J$. Form the product cube $[0,1]^J$, with boundary the tuples having at least one coordinate equal to $0$ or $1$. The corresponding set of generalized homotopy classes consists of continuous maps from the cube to $X$ that equal $x$ on its boundary, modulo homotopies that keep this boundary fixed throughout. For $n$ coordinates this is $\pi_n(X,x)$; when there are no coordinates, the cube has one point and the boundary is empty. In that case the set of classes is naturally in bijection with the path components of $X$.

## Idea

A loop is a one-coordinate cube with both ends attached to the base point. In higher dimensions one attaches the entire boundary instead, leaving an interior that can wrap around a hole in the target. An [Eilenberg–MacLane space](../is-eilenberg-maclane-space.md) is specified by prescribing these groups in every degree.

## Statements

- [Homotopy classes of generalized loops on a cube (`HomotopyGroup`)](cube-indexed-homotopy-classes.md)
- [Relative homotopy groups](relative-homotopy-group.md) — Generalizes the based cube construction to a pair of spaces, with part of the boundary allowed to lie in the subspace.
- [The long exact sequence of a pair](homotopy-les-pair.md) — Relates the absolute groups of a space and a subspace to the intervening relative groups.
- [Connectivity of a pair](n-connected-pair.md) — Measures how far up in dimension the relative groups of a pair vanish.
- [Relative classes and the quotient of a CW pair](cw-pair-quotient-homotopy-isomorphism.md) — Compares relative homotopy classes with absolute classes after collapsing a subcomplex.
- [CW approximation of pairs](cw-approximation-pairs.md) — Replaces a pair by a cellular model without losing its weak homotopy information.
- [CW approximation of spaces](cw-approximation-theorem.md) — Provides a cellular model preserving the absolute homotopy groups.
- [Homotopy excision](homotopy-excision-theorem.md) — Compares the relative groups in a decomposition into subcomplexes over an explicit range of dimensions.
- [The disk-extension criterion](homotopy-group-zero-iff-extends-disk.md) — Tests triviality of a spherical homotopy class by extension over a disk.
- [Removing low-dimensional cells](connected-cw-complex-cell-reduction.md) — Translates vanishing in low homotopy degrees into the removal of low-dimensional cells.
- [Connectivity from cell dimensions](cw-pair-high-cells-connected.md) — Reads off a range of vanishing relative groups from the dimensions of attached cells.
- [Exact sequences of pointed sets](exact-sequence-pointed-sets.md) — Describes the pointed-set exactness used at the low-dimensional end of the homotopy sequence.
- [Compressing a relative class into the subspace](homotopy-compression-criterion.md) — Tests whether a relative homotopy class can be deformed into the subspace.
- [The compression lemma](homotopy-compression-lemma.md) — Uses vanishing relative classes to deform an entire cellular map into a subspace.
- [Homotopy invariance](homotopy-equivalence-homotopy-groups.md) — Shows that homotopy equivalences preserve the groups obtained from the cube construction.
- [The finite-dimensional cube and its group operation](homotopy-group.md) — Specializes to a positive finite number of coordinates and supplies the group operation by concatenation.
- [The based sphere model](homotopy-group-based-sphere-maps.md) — Replaces the finite cube with its boundary collapsed by a based sphere.
- [The homomorphism induced by a based map](homotopy-group-induced-homomorphism.md) — Describes the effect on classes of composing a representative with a based map.
- [Connectivity of a space](n-connected-space.md) — Uses simultaneous vanishing of the low homotopy groups to define connectivity.
- [Relative groups and maps of pairs](relative-homotopy-induced-map.md) — Extends the induced-map construction to relative classes of maps of pairs.
- [Weak homotopy equivalence](weak-homotopy-equivalence.md) — Uses all degrees and base points together to test for weak homotopy equivalence.

## In Mathlib

- [The empty-index bijection with the path components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L473 "homotopyGroupEquivZerothHomotopyOfIsEmpty")
