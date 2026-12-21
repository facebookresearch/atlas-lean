# The two captains agree on optimal available picks

Let $A$ be red's finite holdings and $R$ the finite remaining roster of the same item type.
Suppose the deck contains $r+1$ red and $b+1$ blue cards, with one card per remaining item.
For arbitrary real payoff $f$ on the final red team and any available $i$, choosing $i$ after a
red draw maximizes continuation value exactly when choosing it after a blue draw minimizes
continuation value. The comparison is with every available item and includes all ties. The
removed card is not replaced. In legal positions $A$ is disjoint from $R$; the formula also
holds when existing holdings are retained despite overlap.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of Theorem 9.2.1 to be extended to a balanced roster, with one card per player and equal initial color counts. It does not state the equivalence for arbitrary remaining quotas and all ties. The result for both possible next colors at a feasible position is proved here.
