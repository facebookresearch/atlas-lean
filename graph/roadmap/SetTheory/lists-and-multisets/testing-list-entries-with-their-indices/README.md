# Testing list entries with their indices

Let $l$ be a list, $n$ a natural number and $p$ a predicate on pairs consisting of an entry and a natural number. Enumerating $l$ from $n$ gives the list of pairs $(l_i,n+i)$ in position order, where $l_i$ is the entry at position $i$, starting at zero. The predicate $p$ holds for every pair in this enumeration exactly when $p(l_i,n+i)$ holds for every natural number $i$ strictly less than the length of $l$.

## Idea

The offset changes the attached labels without moving the entries.

## Statements

- [Testing list entries with their indices (`List.forall_mem_zipIdx`)](testing-list-entries-with-their-indices.md).
