# Repeated occurrences in a list

A value $x$ occurs in duplicate if an occurrence of $x$ is prepended to a tail already containing $x$, or if a tail already contains $x$ in duplicate and any new value is prepended. These rules generate the predicate.

## Sources

- Mathlib, [`List.Duplicate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Duplicate.lean#L30 "List.Duplicate").
