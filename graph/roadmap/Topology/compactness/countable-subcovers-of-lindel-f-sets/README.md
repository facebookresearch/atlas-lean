# Countable subcovers of Lindelöf sets

Let $S$ be a Lindelöf subset of a topological space $X$. Here that means that every proper filter containing $S$ and closed under countable intersections has a cluster point in $S$: every neighbourhood of that point meets every filter member. For any open cover $(U_i)_{i\in I}$ of $S$ in $X$, some countable subset $J\subseteq I$ satisfies $S\subseteq\bigcup_{i\in J} U_i$. Countable includes finite.

## Idea

The original index set can be uncountable. The conclusion says a countable selection from that very cover suffices, not that all open sets of the space have a countable basis.

## Statements

- [Extracting a countable family from an open cover (`IsLindelof.elim_countable_subcover`)](extracting-a-countable-family-from-an-open-cover.md)
