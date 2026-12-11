# Dominion in a parity game

Let $G$ be a finite loopless parity game with no dead ends and positive priorities, and let $P$ be one of the players, Even or Odd. A set $D$ of vertices is a **dominion** for $P$ in $G$ if, from each $v\in D$, player $P$ has a strategy such that every play starting at $v$ and following that strategy satisfies both conditions:

- every vertex visited belongs to $D$;
- the largest priority visited infinitely often has parity $P$.

The same strategy must ensure both conditions against every choice of the opponent. The strategy may depend on $v$ and on the history of the play. The definition includes the empty set.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Winner of a play in a parity game](../../parity-games/won-by.md)

## Proof depends on

None.

## Sources

- P. Parys, [“Parity Games: Zielonka's Algorithm in Quasi-Polynomial Time”](https://doi.org/10.4230/LIPIcs.MFCS.2019.10), MFCS 2019, §2, p. 10:4 (the conjunction of the parity and safety conditions).
