# A winning single-coin transfer

For any natural row length and finite multiset $S$ of slot indices, let $X$ be the xor of
its odd-occupancy indices. If $X\ne0$, some occupied index $i$ has $j=i\oplus X\lt i$.
Moving one coin from $i$ to $j$ is legal and leaves a losing board, even if $j$ was already
occupied. All other coins, including any other occurrences of $i$, stay in place.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.3, p. 32, poses the game and the outcome question. The explicit xor transfer and its guarantee are proved here.
