# Two reductions have a common continuation

A signed word on a set $S$ is a finite sequence of letters $s$ and $s^{-1}$ for $s\in S$. A reduction deletes an adjacent pair consisting of a letter and its formal inverse; write $u\leadsto v$ if zero or more such deletions turn $u$ into $v$. For any words $u,v,w$ with $u\leadsto v$ and $u\leadsto w$, there is a word $z$ with $v\leadsto z$ and $w\leadsto z$. None of the words is required to be nonempty or fully reduced.

Source: Mathlib, [FreeGroup.Red.church_rosser](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L198 "FreeGroup.Red.church_rosser").
