# Cover the adjacent cells beginning at a specified index

For a finite set $S$ of free natural-number cell indices and natural $i$, remove $i$ and
$i+1$ from $S$. This formula represents a placement when both cells are available and belong
to the board; on an illegal input it merely deletes whichever of the two indices occur.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.8, p. 33, for strip placements; the set encoding is defined here.
