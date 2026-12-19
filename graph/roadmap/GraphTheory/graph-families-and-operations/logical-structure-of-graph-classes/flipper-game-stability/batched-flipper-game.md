# The batched Flipper game

Fix $r\in\mathbb N$ and a function $g:\mathbb N\to\mathbb N$ with $g(i)\ge 1$ for every $i\ge 1$. The *batched Flipper game of radius $r$ with budget $g$* is played on a nonempty simple undirected graph $G_0=G$ like [the Flipper game at fixed radius](radius-flipper-game.md), except for Flipper's move. In round $i$, starting at $i=1$:

1. If $G_{i-1}$ has exactly one vertex, Flipper wins.
2. Otherwise Localizer chooses a vertex $v$ of $G_{i-1}$. Keep the induced subgraph $H$ on all vertices joined to $v$ by a path of length at most $r$ in $G_{i-1}$, including $v$ itself.
3. Flipper chooses a set $\mathcal F$ of at most $g(i)$ atomic flips $(A,B)$ with $A,B\subseteq V(H)$. The next arena is $G_i=H\oplus\mathcal F$.

Winning within $k$ rounds means, as in the radius-$r$ game, forcing a win by round $k$ against every sequence of legal Localizer moves.

The condition $g(i)\ge 1$ is this page's convention; the source allows any $g:\mathbb N\to\mathbb N$.

## Depends on

- [Atomic flips](atomic-flips.md)
- [The Flipper game at fixed radius](radius-flipper-game.md)

## Proof depends on

None.

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, “Variants,” item “Batched flipping,” p. 128:8.
