# Proportional representation with one vote per seat per voter

In a finite nonempty slate, fill $k$ seats with $k$ no greater than the number of candidates.
Give each of $m+n>0$ voters exactly $k$ whole votes. A group of $m$ can ensure inclusion of any
specified set of at most $\lfloor km/(m + n)\rfloor$ candidates, no matter how the other $n$
voters allocate their tokens and how score ties are settled. All counts are natural numbers.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8, p. 231, state and ask for the floor guarantee. The whole-vote budget of $k$ per voter is a sufficient convention here, not a budget specified in the exercise; this tie-robust version is proved here.
