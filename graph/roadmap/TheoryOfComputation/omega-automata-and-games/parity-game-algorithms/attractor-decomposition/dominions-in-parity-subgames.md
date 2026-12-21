# Dominions in parity subgames

Let $G$ be a finite [parity game](../../parity-games/parity-game.md) without self-loops,
with positive integer priorities and the max-parity condition. Let $U$ be a set of vertices
in which each vertex has a successor in $U$. The subgame on $U$ keeps the owners and
priorities and only those moves with both endpoints in $U$.

For a player $P$, a set $D \subseteq U$ is a **dominion** of $P$ in this subgame if,
for every $v \in D$, there is a strategy of $P$ in the subgame such that every play
from $v$ consistent with the strategy satisfies both conditions:

- every vertex visited belongs to $D$;
- the largest priority seen infinitely often has parity $P$.

The strategy may depend on $v$ and may use the whole finite history of the play. The
empty set qualifies, including in the empty subgame.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Plays of a parity game](../../parity-games/is-play.md)
- [Winner of a play in a parity game](../../parity-games/won-by.md)
- [Strategies on histories](../../muller-rabin-and-streett-games/strategy.md)
- [Consistency with a strategy](../../muller-rabin-and-streett-games/consistent.md)

## Sources

- K. Lehtinen, P. Parys, S. Schewe and D. Wojtczak, [*A Recursive Approach to Solving Parity Games in Quasipolynomial Time*](https://lmcs.episciences.org/8953), *Logical Methods in Computer Science* 18(1:8), 2022, §2, p. 8:3 (strategies, subgames and dominions).
