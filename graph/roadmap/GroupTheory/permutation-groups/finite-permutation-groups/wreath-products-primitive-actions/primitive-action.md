# Primitive and imprimitive actions

Let a group $G$ act transitively on a set $X$ with at least two points. The action is *primitive* if the only $G$-invariant partitions are the partition into singletons and the partition whose sole part is $X$. It is *imprimitive* if $G$ preserves a partition other than these two.

## Depends on

- [Transitive action](../../group-actions/transitive-action.md)
- [Invariant partition of a group action](invariant-partition.md)

## Remarks

The block formulation in [`MulAction.IsPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L91 "MulAction.IsPreprimitive") requires pretransitivity and requires every block to be the whole set or to have at most one point. It makes sense for a family of maps $X\to X$ indexed by a set of scalars and imposes no lower bound on the number of points. For the group actions considered here, the [translate criterion](block-translate-criterion.md) identifies the nonempty blocks with the parts that can occur in invariant partitions.

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.2, p. 43, definitions before Proposition 2.1.2 (partitions expressed by their equivalence relations).
