# Blocks of a scalar action

Let $M$ be a set of scalars operating on a set $X$. For $B\subseteq X$ put $mB=\{m\cdot b:b\in B\}$. The subset $B$ is a block if, for all $m,n\in M$, distinct translates $mB$ and $nB$ are disjoint. The empty subset is allowed, and no multiplication law is required of $M$.

## Idea

Let a group $G$ act on itself by left multiplication, and take a subgroup $H$. The translates of $H$ are its left cosets: if $gH$ and $kH$ have even one element in common, they are the same coset. Thus $H$ is a block.

Sources:

- Mathlib, [`MulAction.IsBlock`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Blocks.lean#L171 "MulAction.IsBlock").
- Mathlib, [`MulAction.isBlock_subgroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Blocks.lean#L477 "MulAction.isBlock_subgroup").

## Statements

- [The block condition on translates of a subset](translate-test.md)
- [Systems of blocks for a group action](block-system.md) — uses the single-block condition for every part of a partition.
- [Primitivity on a minimal block](minimal-block-stabilizer-action.md) — characterizes minimal blocks with at least two points by the action of their setwise stabilizer.
