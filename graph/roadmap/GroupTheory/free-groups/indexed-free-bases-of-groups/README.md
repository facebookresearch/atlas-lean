# Indexed free bases of groups

For a group $G$ and an index set $I$, an $I$-indexed free basis consists of an isomorphism $b:G\to F(I)$. Here $F(I)$ consists of words in the letters of $I$ and their inverses, modulo adjacent inverse cancellations; multiplication concatenates words and the empty word is the identity. The basis element labelled $i$ is the inverse image under $b$ of the one-letter word $i$. The index set need not be finite or nonempty.

## Idea

A free basis provides coordinates without prescribing names for elements of $G$: translate an element to a word, then read that word using the chosen images of the basis elements in the target group.

Sources:

- Main statement: Mathlib, [FreeGroupBasis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/IsFreeGroup.lean#L68 "FreeGroupBasis").
- Idea: Mathlib, [FreeGroupBasis.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/IsFreeGroup.lean#L168 "FreeGroupBasis.lift").

## Statements

- [A basis specified by a free-group isomorphism](basis-data.md) — `FreeGroupBasis`.
- [Agreement on an indexed free basis determines a homomorphism](homomorphism-extensionality.md) — shows how to use the basis to compare two maps from the group.
