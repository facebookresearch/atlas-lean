# Winner of balanced bipartite vertex naming

For a bipartite graph $E$ on two finite sides with equal cardinality $n$ and decidable
equality of labels, the second player can force a win exactly when a perfect matching
exists. The first player, who may name any left vertex initially, can force a win exactly
when no such matching exists. The players alternate adjacent fresh names; inability to
name a vertex loses. For $n=0$ the first player is stuck and the empty matching is perfect.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Exercise 3.5, p. 71, asks for the two winning directions. The equivalences for these strategy predicates and the empty-board case are proved here.
