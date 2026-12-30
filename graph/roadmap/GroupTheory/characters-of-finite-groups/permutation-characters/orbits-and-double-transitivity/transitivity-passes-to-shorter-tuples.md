# Transitivity passes to shorter tuples

Let a group $G$ act on a finite set $X$, and let $m$ and $k$ be natural numbers with $m\le k\le |X|$. Suppose $G$ acts [transitively on ordered $k$-tuples of distinct points](../../../permutation-groups/finite-permutation-groups/multiply-transitive-groups/transitivity-on-tuples.md) of $X$. Then $G$ acts transitively on ordered $m$-tuples of distinct points: for any two such tuples, a single element of $G$ sends each entry of the first to the corresponding entry of the second. For $m=0$ there is just the empty tuple, including when $X$ is empty.

## Sources

- The mathlib Community, *mathlib4*, [`MulAction.isMultiplyPretransitive_of_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L293-L307 "MulAction.isMultiplyPretransitive_of_le").
