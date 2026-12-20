# Pointwise stabilizers and their complementary actions

Let a group $G$ act on $X$, and let $S\subseteq X$. Its pointwise stabilizer is the subgroup consisting of all $g\in G$ such that $g\cdot x=x$ for every $x\in S$. The product and inverses are inherited from $G$, and the identity is $1_G$. The pointwise stabilizer of the empty set is all of $G$.

## Idea

Fixing each marked point leaves the unmarked points available to move. An unmarked point cannot land on a marked one: the inverse permutation would have to fix that marked point as well.

Source: Mathlib, [`fixingSubgroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/FixingSubgroup.lean#L111 "fixingSubgroup").

## Statements

- [The subgroup fixing a subset point by point](pointwise-stabilizer.md)
- [Subaction on the complement of a fixed subset](complement.md) — uses the subgroup just defined as the acting group on the remaining points.

## In Mathlib

- [The stabilizer of one point acting away from that point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/SubMulAction/OfStabilizer.lean#L54 "SubMulAction.ofStabilizer")
