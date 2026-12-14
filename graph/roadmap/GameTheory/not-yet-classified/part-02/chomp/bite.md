# A bite in Chomp

In a board of $m+1$ columns and $n+1$ rows, take coordinates from the
lower left. For remaining squares $P$ and a square $c$, keep just the elements of $P$ that are
strictly to the left of $c$ or strictly below it. When $c$ lies in $P$, these are the squares
left by a bite at $c$.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Example 1.0.1, p. 12, specifies the bite rule. The coordinate filter on a finite set of remaining squares is its formulation here.
