# Translate criterion for a block of imprimitivity

Let a group $G$ act transitively on a set $X$, and let $B$ be a nonempty subset of $X$. Then $B$ is a block of imprimitivity, meaning a part of some $G$-invariant partition of $X$, if and only if each $g\in G$ satisfies

$$
gB=B \quad\text{or}\quad gB\cap B=\varnothing.
$$

## Depends on

- [Transitive action](../../group-actions/transitive-action.md)
- [Invariant partition of a group action](invariant-partition.md)

## Remarks

The predicate [`MulAction.IsBlock`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Blocks.lean#L171 "MulAction.IsBlock") compares all pairs of translates. It allows the empty set; a part of a partition is nonempty. The equivalence above identifies the nonempty sets satisfying the translate test with parts of invariant partitions in a transitive action.

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.2, Proposition 2.1.2 and its proof, p. 43.
