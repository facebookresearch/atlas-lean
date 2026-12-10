# Iterated elimination of weakly dominated strategies depends on order

Let player 1 choose a row $T$, $M$ or $B$ and player 2 a column $L$ or $R$, each maximizing their own payoff, with payoff pairs (player 1's payoff first, columns in the order $L$, $R$) $(1,1), (0,0)$ in row $T$, $(1,1), (2,1)$ in row $M$ and $(0,0), (2,1)$ in row $B$. Starting from all strategies, delete one surviving strategy at a time: a surviving strategy of a player may be deleted when another surviving strategy of the same player pays that player at least as much against every surviving strategy of the opponent and strictly more against at least one. Then deletions can reach both $\{M, B\} \times \{R\}$ and $\{T, M\} \times \{L\}$, and neither of these rectangles admits a further deletion. Their sets of profiles differ, and so do their payoff images, $\{(2,1)\}$ and $\{(1,1)\}$.

Proof. Both $T$ and $B$ are weakly dominated by $M$. Removing $T$ first makes $L$ weakly dominated by $R$, and removing $L$ leaves $\{M, B\} \times \{R\}$; removing $B$ first makes $R$ weakly dominated by $L$, and removing $R$ leaves $\{T, M\} \times \{L\}$. On each of the two rectangles every profile has the same payoff pair, so no surviving strategy pays strictly more than another.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
