# Recursion over exactly the legal placements

Given a strip of natural length $n$ and finite free set $S$, the mover loses if and only if
for each legal start $i$, the position obtained by covering $i,i+1$ does not lose for the
next player. This equivalence includes the empty strip and any terminal free set.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.8, p. 33, for the last-move rule; the recursion for this encoding is proved here.
