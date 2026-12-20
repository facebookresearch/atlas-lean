# Normal-play losing positions of the domino game

For any natural row length $n$ and any finite set $S$ of free natural indices, the mover
loses if every legal placement leaves a winning turn for the opponent. With no legal move
the mover loses. Only indices below $n$ can be used. Evaluation stops after at most $|S|$
turns, since each placement consumes two previously free cells.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.8, p. 33, for the normal-play rule; the finite evaluator and its depth bound are derived here.
