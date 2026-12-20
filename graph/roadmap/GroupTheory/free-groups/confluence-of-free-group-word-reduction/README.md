# Confluence of free-group word reduction

A signed word on a set $S$ is a finite sequence of letters $s$ and $s^{-1}$ for $s\in S$. A reduction deletes an adjacent pair consisting of a letter and its formal inverse; write $u\leadsto v$ if zero or more such deletions turn $u$ into $v$. For any words $u,v,w$ with $u\leadsto v$ and $u\leadsto w$, there is a word $z$ with $v\leadsto z$ and $w\leadsto z$. None of the words is required to be nonempty or fully reduced.

## Idea

Two cancellations at disjoint positions can be performed in either order. If the inverse pairs overlap, deleting either pair leaves the same letter. This is the local comparison behind confluence.

Sources:

- Main statement: Mathlib, [FreeGroup.Red.church_rosser](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L198 "FreeGroup.Red.church_rosser").
- Idea: Mathlib, [FreeGroup.Red.Step.diamond](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L182 "FreeGroup.Red.Step.diamond").

## Statements

- [Two reductions have a common continuation](common-continuation.md) — `FreeGroup.Red.church_rosser`.
- [Two single cancellations agree or meet in one step](single-step-diamond.md) — supplies the one-step comparison used to join longer reduction sequences.
