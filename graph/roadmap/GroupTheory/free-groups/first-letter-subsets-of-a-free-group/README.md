# First-letter subsets of a free group

Let $S$ be a set with decidable equality. For a signed letter $a$ (a generator in $S$ or its formal inverse), define $C_a$ to be the subset of the free group $F(S)$ consisting of elements whose reduced word has first letter $a$. The empty word has no first letter and hence the identity is not in $C_a$.

## Idea

Cancel the first letter of a nonempty reduced word. The suffix is empty or starts with a letter other than the inverse of the deleted one. These two possibilities account for the original point and the remaining first-letter sets in the orbit formula.

Sources:

- Main statement: Mathlib, [FreeGroup.startsWith](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Orbit.lean#L31 "FreeGroup.startsWith").
- Idea: Mathlib, [FreeGroup.Orbit.duplicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Orbit.lean#L74 "FreeGroup.Orbit.duplicate").

## Statements

- [The elements whose reduced word begins with a chosen letter](prescribed-first-letter.md) — `FreeGroup.startsWith`.
- [Deleting the initial letter in a restricted orbit](restricted-orbit.md) — translates the first-letter partition of nonempty reduced words into an identity between sets of orbit points.
