# Remaining horizon from a visited set

With $n$ board positions there are $2n$ states
including the side to move. If $v$ states are already marked as visited, a legal continuation
contains at most $2n-v$ further moves.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §1.2, Lemma 1.2.3 and proof, p. 21, for progressive boundedness by counting states; the bound from an arbitrary visited set is proved here.
