# Legal moves on a partially occupied strip

For a natural length $n$ and a finite set $S$ of free cell indices, a natural $i$ is a legal
start if both $i$ and $i+1$ belong to $S$ and $i+1\lt n$. Cells are numbered from zero. Therefore
even if $S$ contains numbers outside the strip, these cannot be used in a placement.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.8, p. 33, for adjacency and nonoverlap; this finite-board encoding is defined here.
