# Xor of the odd-occupancy slots

For a natural number $n$ of slots and a finite multiset $S$ of coin locations, combine by
bitwise exclusive or the indices $i$ whose multiplicity in $S$ is odd. Each such index is
included once, even when it carries several coins; the empty xor is zero.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.3, p. 32, poses the outcome question; this occupancy statistic is defined here for its solution.
