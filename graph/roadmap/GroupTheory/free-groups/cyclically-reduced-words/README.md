# Cyclically reduced words

A signed word on a set $S$ is a finite sequence of letters $s$ and $s^{-1}$ for $s\in S$. A word is cyclically reduced if no adjacent pair consists of a letter followed by its inverse and, whenever the word is nonempty, the last and first letters are not inverses either. This includes the empty word and words of one letter.

## Idea

Imagine writing the letters around a circle. The additional neighbouring pair is exactly the pair that meets when two copies of the word are written in succession.

Sources:

- Main statement: Mathlib, [FreeGroup.IsCyclicallyReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/CyclicallyReduced.lean#L40 "FreeGroup.IsCyclicallyReduced").
- Idea: Mathlib, [FreeGroup.IsCyclicallyReduced.flatten_replicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/CyclicallyReduced.lean#L70 "FreeGroup.IsCyclicallyReduced.flatten_replicate").

## Statements

- [The end-to-start cancellation test](end-to-start-test.md) — `FreeGroup.IsCyclicallyReduced`.
- [Repeated copies stay cyclically reduced](repeating-a-word.md) — applies the end-to-start test at every join between successive copies.
