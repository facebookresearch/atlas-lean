# Value at any feasible quota position

Let $A$ be the finite red holdings and $R$ a finite set of available items, and let the red
captain receive an arbitrary real score $f$ of the final red holdings, with the opposite
payoff for blue. Draw without replacement from $r$ red and $b$ blue cards with $r+b=|R|$.
Each revealed card lets its captain choose any remaining item. The game's value is the mean
of $f(A\cup T)$ over all $r$-element subsets $T$ of $R$. Holdings and available items may
overlap in this formula; a legal team-selection position has them disjoint. Empty rosters
and exhausted colors are included.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of Theorem 9.2.1 to be extended to a balanced roster, with one card per player and equal initial color counts. It does not give the displayed value at an intermediate position. The uniform subset formula with general remaining quotas, boundary cases and the overlap convention is proved here.
