# Uniform optimal strategies for Hide and Seek

On a finite bipartite board with at least
one marked cell, a seeker chooses one row or column and a hider chooses one marked cell. The
seeker scores one on an incidence and zero otherwise. Uniform play on any minimum line cover
$C$ guarantees at least $1/|C|$ against any mixed hiding strategy. Uniform play on any maximum
matching $M$ concedes at most $1/|M|$ against any mixed seeking strategy. Moreover $|C|=|M|$, so
the two guarantees meet.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, §3.2, p. 59, gives the reciprocal cover and matching guarantees; Lemma 3.2.5 and Corollary 3.2.6, p. 62, give equality of the sizes and optimality of uniform play. The graph-incidence sums against arbitrary mixed opponents, for a nonempty edge set, are verified here.
