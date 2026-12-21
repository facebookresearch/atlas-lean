# A supremum operation on a subset with a default

Let $P$ be a preorder with a designated operation $q$ from its subsets to $P$, not assumed to satisfy least-upper-bound laws. Let $S\subseteq P$ have a chosen default member $d$. For a subset $T$ of the type of members of $S$, write $T'$ for its underlying subset of $P$. The induced operation returns $q(T')$ as a member of $S$ if $T$ is nonempty, bounded above in $S$ and $q(T')\in S$; otherwise it returns $d$.

## Sources

- Mathlib, [`subsetSupSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteLatticeIntervals.lean#L41 "subsetSupSet").
