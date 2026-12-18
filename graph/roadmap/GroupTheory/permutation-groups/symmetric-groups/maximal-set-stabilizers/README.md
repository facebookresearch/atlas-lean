# Maximal set stabilizers

Let $S$ be a nonempty proper subset of a finite set $X$, with $|X|\ne 2|S|$. The permutations of $X$ that carry $S$ onto itself form a maximal proper subgroup of the symmetric group: the only subgroup strictly containing it is the full symmetric group.

## Idea

To see why the sizes matter, imagine two equal halves of at least two points each. The permutations preserving the partition may exchange the halves, so they form a larger group than the stabilizer of $S$. But swapping just one point from each half breaks the partition, so this larger group is still proper. Unequal sizes rule out that intermediate group.

Source: Mathlib, [`Equiv.Perm.isCoatom_stabilizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/MaximalSubgroups.lean#L392 "Equiv.Perm.isCoatom_stabilizer").

## Statements

- [Maximality of an unequal-part stabilizer in the symmetric group](symmetric-set-stabilizer.md)
- [Maximality of an unequal-part stabilizer in the alternating group](alternating-set-stabilizer.md) — gives the corresponding maximality statement inside the alternating group rather than the symmetric group.
