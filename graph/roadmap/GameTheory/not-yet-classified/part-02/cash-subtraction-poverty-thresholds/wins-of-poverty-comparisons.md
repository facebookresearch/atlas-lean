# Cash-block comparisons decide the poor player's game

Fix a finite nonempty set of positive integer removals with minimum $m$, a nonnegative heap
size $n$, and public nonnegative integer balances $d$ (player on turn) and $e$ (opponent).
A move costs one dollar per stone, charged to the mover. Write $n=2mq+i$, $0\le i<2m$.
If $e\lt mq+\max(i+1-m,0)$ and $\lfloor d/m\rfloor>\lfloor e/m\rfloor$, the mover can win.
If $d\lt mq+\min(i+1,m)$ and $\lfloor d/m\rfloor\le\lfloor e/m\rfloor$, the mover loses.

## Sources

- Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1), 12 November 2015, §3, Theorem 3.5, both parts.
