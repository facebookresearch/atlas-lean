# Extracting a countable family from an open cover

Let $S$ be a Lindelöf subset of a topological space $X$. Here that means that every proper filter containing $S$ and closed under countable intersections has a cluster point in $S$: every neighbourhood of that point meets every filter member. For any open cover $(U_i)_{i\in I}$ of $S$ in $X$, some countable subset $J\subseteq I$ satisfies $S\subseteq\bigcup_{i\in J} U_i$. Countable includes finite.

## Sources

Source: Mathlib, [`IsLindelof.elim_countable_subcover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Lindelof.lean#L132 "IsLindelof.elim_countable_subcover").
