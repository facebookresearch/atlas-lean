# Opening at a vertex exposed by a maximum matching wins

Let $M$ be a maximum matching on finite left and right sets $A,B$ with decidable label
equality. If $x\in A$ is unmatched, the first player can force a win even when required to
open at $x$. After any adjacent fresh right reply $y$, there is a matched partner $a$ of
$y$ at which the first player can continue and force a win. Thus alternate edges of the
resulting path are matching edges; the named $x,y$ cannot be reused. Isolated openings
win without a reply. The two sides need not have equal size for this statement.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, Exercise 3.5, p. 71, hints at a maximum matching and unmatched opening on the balanced graph. The mate replies, residual maximal cardinality and finite win for these arbitrary remaining sets are proved here.
