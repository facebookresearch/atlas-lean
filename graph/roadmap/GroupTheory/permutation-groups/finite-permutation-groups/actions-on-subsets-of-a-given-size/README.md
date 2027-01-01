# Actions on subsets of a given size

Let a group $G$ act on a set $X$ with decidable equality, and fix a natural number $n$. Among the finite subsets of $X$, those of cardinality $n$ form a $G$-invariant subset under the action $S\mapsto\{g\cdot x:x\in S\}$ of each $g\in G$. This defines the restricted action on the $n$-element subsets, even if there are none.

## Idea

Here the points in a subset have no assigned positions. A group element acts on the whole subset by sending each member to its image.

Source: Mathlib, [`Set.powersetCard.subMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/SubMulAction/Combination.lean#L57 "Set.powersetCard.subMulAction").

## Statements

- [The invariant family of subsets of prescribed cardinality](action-on-unordered-subsets.md)
- [Transitivity on tuples gives transitivity on subsets](from-tuples-to-subsets.md)
- [Rank of the symmetric group on $k$-subsets](rank-on-k-subsets.md)
