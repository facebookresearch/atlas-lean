# Removing repeated list entries from the front

With decidable equality, to remove repetitions from a list starting with $a$, first remove repetitions from its tail. If that tail result contains $a$, return it unchanged; otherwise prepend $a$ to it.

## Sources

- Mathlib, [`List.dedup_cons'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Dedup.lean#L45 "List.dedup_cons'").
