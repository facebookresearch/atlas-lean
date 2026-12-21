# Recipients of a moving-knife run

Let a finite set $S$ of players with decidable equality start a run at a cut $x$, with an
arbitrary earlier history and real stopping rule. In each contested round the calls lie from
$x$ to $1$, the earliest caller takes the prefix (ties can go to any earliest caller), and
that player leaves. The last player takes the remainder. The list of recipients of the new
awards has no repetitions and contains exactly the members of $S$.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, §11.1, p. 194. The protocol removes each recipient before continuing. The list membership and nonrepetition assertions for all histories and tie choices are proved here, not stated separately in the book.
