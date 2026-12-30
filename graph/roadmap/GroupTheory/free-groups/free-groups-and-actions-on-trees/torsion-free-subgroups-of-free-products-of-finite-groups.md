# Torsion-free subgroups of a free product of two finite groups are free

Let $G$ and $H$ be finite groups. Every torsion-free subgroup of the free product $G\ast H$ is a free group.

## Depends on

- [Free product of monoids and groups](../free-products/free-product.md)
- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Is Tree coset Graph](../kurosh-rank/is-tree-coset-graph.md)
- [A group is free if and only if it acts freely on a tree](free-groups-are-the-groups-acting-freely-on-trees.md)
- [Stabilizers of points in one orbit are conjugate](../../permutation-groups/group-actions/stabilizers-in-one-orbit-are-conjugate.md)
- [Stabilizer under restriction to a subgroup](../../permutation-groups/group-actions/orbits-stabilizers-and-blocks/the-orbit-equivalence-relation/stabilizer-under-restriction-to-a-subgroup.md)
- [Eq one of finite of is Mul Torsion Free](../../abelian-groups/units-of-a-field-modulo-roots-of-unity/eq-one-of-finite-of-is-mul-torsion-free.md)
- [Freeness on vertices and absence of inversions](is-free-graph-action-iff.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the action of $G\ast H$ on the coset tree by left translation, the identification of the vertex stabilizers (conjugates of $G$ and $H$, hence finite) and the triviality of edge stabilizers, and the conclusion that a torsion-free subgroup meets every stabilizer trivially, acts freely and is therefore free.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 3.2.13 (with a sketch of proof).
- Trees as in Mathlib's [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56 "SimpleGraph.IsTree"): a simple graph that is connected, which includes being non-empty, and has no cycles; this matches Löh, Definitions 2.1.1, 2.1.6 and 2.1.8.
