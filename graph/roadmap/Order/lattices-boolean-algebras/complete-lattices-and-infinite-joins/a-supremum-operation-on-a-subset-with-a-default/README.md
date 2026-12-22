# A supremum operation on a subset with a default

Let $P$ be a preorder with a designated operation $q$ from its subsets to $P$, not assumed to satisfy least-upper-bound laws. Let $S\subseteq P$ have a chosen default member $d$. For a subset $T$ of the type of members of $S$, write $T'$ for its underlying subset of $P$. The induced operation returns $q(T')$ as a member of $S$ if $T$ is nonempty, bounded above in $S$ and $q(T')\in S$; otherwise it returns $d$.

## Idea

The fallback makes this operation defined even when the ambient choice falls outside the subset.

## Statements

- [A supremum operation on a subset with a default (`subsetSupSet`)](a-supremum-operation-on-a-subset-with-a-default.md).
