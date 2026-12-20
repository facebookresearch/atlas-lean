# The optimal strategy sets of a finite zero-sum matrix game are convex

Let $m, n \ge 1$ and let $A$ be a real $m \times n$ matrix, read as the zero-sum game in which the row player, playing the mixed strategy $p \in \Delta_m$ against the column player's $q \in \Delta_n$, receives $p^{\mathsf T} A q$ and the column player pays it; $\Delta_k$ is the set of probability vectors in $\mathbb{R}^k$. Then the set of maximin strategies of the row player is a convex subset of $\Delta_m$, and the set of minimax strategies of the column player is a convex subset of $\Delta_n$: if $p, p' \in \Delta_m$ are maximin strategies and $0 \le \lambda \le 1$, then $\lambda p + (1 - \lambda) p'$ is a maximin strategy, and if $q, q' \in \Delta_n$ are minimax strategies and $0 \le \lambda \le 1$, then $\lambda q + (1 - \lambda) q'$ is a minimax strategy.

## Depends on

- [Maximin strategy of a zero-sum matrix game](../optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md)
- [Minimax strategy of a zero-sum matrix game](../optimal-strategies-of-a-zero-sum-matrix-game-for/is-minimax-strategy.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Maximin strategies are those guaranteeing the value](../is-maximin-strategy-iff.md), for the row player
- [Minimax strategies are those conceding at most the value](../is-minimax-strategy-iff.md), for the column player
- [Convexity of the standard simplex](../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/convex-range-weights.md), so that the mixture is a mixed strategy

## Sources

- M. Dresher, *Games of Strategy: Theory and Applications*, Prentice-Hall, Englewood Cliffs, N.J., 1961: Chapter 3, §3 "Convex set of optimal strategies", p. 39 (two optimal strategies of the maximizing player, Blue, each guarantee at least the value $v$ against every strategy of the opponent, Red, hence so does every mixture of them with weight $0 < \lambda < 1$, which is therefore optimal; the argument applies to Red as well, and the sets $T_1$ and $T_2$ of optimal strategies of Blue and Red are convex). Read in the RAND Corporation's reissue of 2007 (document CB-149-1), a scan of the 1961 edition that keeps its page numbers: <https://www.rand.org/pubs/commercial_books/CB149-1.html> (PDF page 51).
