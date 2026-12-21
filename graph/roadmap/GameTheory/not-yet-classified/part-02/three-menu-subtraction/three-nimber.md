# Exact nimber of the three-heap sum

For natural heap sizes $a,b,c$ and the respective legal removal menus $\{1,3,4\}$,
$\{2,4,6\}$ and $\{1,\ldots,20\}$, the starting game is equivalent in every disjunctive
sum to the Nim heap of size $A(a)\oplus(\lfloor b/2\rfloor\bmod 4)\oplus(c\bmod 21)$.
Here $A$ repeats $0,1,0,1,2,3,2$ from index zero, and $\oplus$ denotes bitwise exclusive or.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.4, p. 32, asks for a single starting outcome; the full nimber formula for all three heap sizes is derived here.
