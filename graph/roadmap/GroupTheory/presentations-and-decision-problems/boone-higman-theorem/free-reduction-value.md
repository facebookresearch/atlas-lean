# Free reduction preserves the represented element

Let $A$ be a set with decidable equality. For a finite word $w$ in the elements of $A$ and their formal inverses, let $[w]$ denote the element it represents in the free group on $A$. Let $r(w)$ be the word obtained by cancelling adjacent inverse pairs until no such pair remains. Then $[r(w)]=[w]$. This includes the empty word, the only word when $A$ is empty.

## Sources

- Mathlib, [`FreeGroup.reduce.self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L179 "FreeGroup.reduce.self").
