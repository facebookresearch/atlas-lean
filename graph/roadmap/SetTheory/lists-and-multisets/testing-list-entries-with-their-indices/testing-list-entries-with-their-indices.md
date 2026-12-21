# Testing list entries with their indices

Let $l$ be a list, $n$ a natural number and $p$ a predicate on pairs consisting of an entry and a natural number. Enumerating $l$ from $n$ gives the list of pairs $(l_i,n+i)$ in position order, where $l_i$ is the entry at position $i$, starting at zero. The predicate $p$ holds for every pair in this enumeration exactly when $p(l_i,n+i)$ holds for every natural number $i$ strictly less than the length of $l$.

## Sources

- Mathlib, [`List.forall_mem_zipIdx`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Enum.lean#L20 "List.forall_mem_zipIdx").
