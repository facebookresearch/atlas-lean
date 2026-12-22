# Transitivity on tuples gives transitivity on subsets

Let a group $G$ act on a set $X$ with decidable equality, and let $n$ be a natural number. Suppose that any ordered $n$-tuple of distinct points can be carried entry by entry to any other by one element of $G$. For all $n$-element subsets $S,T$ of $X$, some $g\in G$ then has $gS=T$, where $gS=\{g\cdot x:x\in S\}$. This does not assume such subsets exist.

Source: Mathlib, [`Set.powersetCard.isPretransitive_of_isMultiplyPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/SubMulAction/Combination.lean#L139 "Set.powersetCard.isPretransitive_of_isMultiplyPretransitive").
