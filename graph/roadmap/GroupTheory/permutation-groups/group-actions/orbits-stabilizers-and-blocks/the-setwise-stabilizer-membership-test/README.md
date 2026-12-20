# The setwise stabilizer membership test

Let a group $G$ act on $X$, let $S\subseteq X$, and let $g\in G$. The element $g$ belongs to the setwise stabilizer $\{h\in G:hS=S\}$ if and only if for every $x\in X$, $g\cdot x\in S$ is equivalent to $x\in S$. This includes $S=\varnothing$ and $S=X$.

## Idea

A permutation can preserve a subset without fixing its points individually: interchanging two elements in the subset and leaving everything else alone preserves membership for every point.

Source: Mathlib, [`MulAction.mem_stabilizer_set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Pointwise/Stabilizer.lean#L45 "MulAction.mem_stabilizer_set").

## Statements

- [Membership in a setwise stabilizer via point membership](membership.md)
