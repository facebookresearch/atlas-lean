# Testing list entries with their indices

For a list and starting natural number $n$, a predicate holds of every pair in its indexed enumeration exactly when it holds of the entry at $i$ paired with $n+i$ for every valid natural position $i$.

## Sources

- Mathlib, [`List.forall_mem_zipIdx`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Enum.lean#L20 "List.forall_mem_zipIdx").
