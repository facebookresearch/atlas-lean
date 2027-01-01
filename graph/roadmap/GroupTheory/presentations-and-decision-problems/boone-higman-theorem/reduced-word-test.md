# Reduced words are the fixed points of free reduction

Let $A$ be a set with decidable equality and $w$ a finite word in letters $a$ and $a^{-1}$ for $a\in A$. Write $r(w)$ for its free reduction, obtained by cancelling adjacent inverse pairs until none remain. Then $w$ has no adjacent inverse pair if and only if $r(w)=w$ as lists of signed letters. The empty word passes this test, also when $A$ is empty.

## Sources

- Mathlib, [`FreeGroup.isReduced_iff_reduce_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L346 "FreeGroup.isReduced_iff_reduce_eq").
