# Winner classification when either balance is poor

For a nonempty finite set of positive integer removals with minimum $m$, take nonnegative
integer heap size $n$ and public integer balances $d,e\ge0$, with $d$ the mover's. Removing
$a$ stones costs the mover $a$ dollars; inability to move loses. Write $n=2mq+i$, $0\le i<2m$.
Poverty means a balance strictly below its own cutoff: $mq+\min(i+1,m)$ for the mover and
$mq+\max(i+1-m,0)$ for the opponent. If exactly one player is poor, that player loses. When
both are poor, the mover wins precisely when their cash buys more minimum moves than the
opponent's cash does. No case with two nonpoor balances is classified here.

## Sources

- Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1), 12 November 2015, §3, Theorem 3.7, all three cases.
