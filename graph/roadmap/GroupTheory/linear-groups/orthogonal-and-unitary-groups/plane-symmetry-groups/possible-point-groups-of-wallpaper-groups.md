# The possible point groups of wallpaper groups

Let $G$ be a wallpaper group in $\mathbb R^2$ and $P$ its group of linear parts. Then $P$ is isomorphic to $C_n$ or $D_n$ for some $n\in\{1,2,3,4,6\}$, where $C_n$ denotes a cyclic group of order $n$ and $D_n$ a dihedral group of order $2n$.

## Depends on

- [Is Crystallographic](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/crystallographic-groups/is-crystallographic.md)
- [Point group of a group of plane isometries](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/discrete-groups-of-plane-isometries/point-group-set.md)
- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md)
- [Dihedral group](../../../group-basics/products-and-standard-examples/dihedral-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Finiteness of the point group of a crystallographic group](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/crystallographic-groups/translation-lattices/finite-point-group.md)
- [Finite symmetry groups of the Euclidean plane](finite-groups-of-plane-isometries.md), applied to $P$ acting by linear isometries
- [The two forms of an orthogonal plane matrix](two-forms-of-an-orthogonal-plane-matrix.md)
- [Full rank of the translation lattice](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/crystallographic-groups/translation-lattices/is-zlattice.md)
- [The point group preserves the translation lattice](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/discrete-groups-of-plane-isometries/point-group-preserves-lattice.md)
- [Lattice endomorphisms are the maps of a full-rank lattice into itself](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/is-lattice-endomorphism-iff-maps-to.md)
- [Crystallographic restriction in the plane](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/rotation-orders/crystallographic-restriction-two.md)

## Sources

Source: Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://judsonbooks.org/aata-files/aata-20260811.pdf), edition dated 4 August 2026, §12.2.1, Theorem 12.2.9, p. 158, and Table 12.2.11, p. 159.

Source: Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://judsonbooks.org/aata-files/aata-20260811.pdf), edition dated 4 August 2026, §12.2, proof of Theorem 12.2.4, pp. 155–156, for finite subgroups of $O(2)$, and §12.2.1, p. 158, for the action on the translation lattice and the statement of Theorem 12.2.9. Judson refers elsewhere for its proof.

Additional reference: Balázs Szendrői, [*Group Theory Part 2*](https://homepage.univie.ac.at/balazs.szendroi/wp-content/uploads/2023/06/Szendroi_groups_for_2023.pdf), University of Vienna lecture notes, summer 2023, §6.2, Theorem 6.2.3, p. 3, for the finite groups of plane isometries, and the paragraphs surrounding Proposition 6.2.8, p. 4, for the role of the crystallographic restriction in classifying point groups.

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the orders of a [cyclic generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean#L138 "orderOf_eq_card_of_forall_mem_zpowers") and the [standard rotation in the dihedral group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L187 "DihedralGroup.orderOf_r_one"), and [preservation of element orders under isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L360 "MulEquiv.orderOf_eq").
