# The safe moving-knife strategy guarantees a proportional share

Take a finite player type with decidable equality and $n$ players, one of whom is $i$.
Player $i$ has a probability measure on the unit cake with no point masses. Start with all
players and the entire interval. In each round with $k>1$ players, $i$, if still present,
calls at the earliest cut worth $1/k$ of the remaining cake to $i$. All other active players
may call anywhere on that remaining interval, using the record of earlier awards. A player
with an earliest call receives the interval up to that call and exits; the final player takes
the remainder. A complete run exists, and in every run, including any resolution of ties,
$i$ receives an interval worth at least $1/n$ by $i$'s own valuation. Shared endpoints have
value zero, including the left endpoint of the original cake.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, §11.1, Definition 11.1.3 and Lemma 11.1.4, p. 194. The lemma gives the one-player $1/n$ guarantee for probability valuations with continuous cumulative functions. Existence of a recorded run and the explicit quantifiers over adaptive calls and all choices among tied players are refinements proved here.
