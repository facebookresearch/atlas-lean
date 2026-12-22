# Repeated copies stay cyclically reduced

A signed word on a set $S$ is a finite sequence of letters $s$ and $s^{-1}$ for $s\in S$. A word is cyclically reduced when no adjacent letters are inverses, even across the join from last to first; the empty word satisfies this condition. If $w$ is cyclically reduced and $n$ is any nonnegative integer, the concatenation of $n$ copies of $w$ is cyclically reduced. For $n=0$ the concatenation is empty.

Source: Mathlib, [FreeGroup.IsCyclicallyReduced.flatten_replicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/CyclicallyReduced.lean#L70 "FreeGroup.IsCyclicallyReduced.flatten_replicate").
