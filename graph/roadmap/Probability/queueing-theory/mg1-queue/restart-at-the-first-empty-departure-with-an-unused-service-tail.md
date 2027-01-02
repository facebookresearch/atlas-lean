# Restart at the first empty departure with an unused service tail

An arrival at time zero starts an M/G/1 queue in an empty system. Let $N(t)$ count further arrivals in $(0,t]$, a right-continuous Poisson process of rate $\lambda>0$. One server works whenever customers are present, in arrival order without interruption, with unlimited waiting space. Service times $B_1,B_2,\ldots$ in arrival order are independent copies of $B\ge0$, independent of $N$. Assume $0 < b=\mathbb E B < \infty$ and $\lambda b < 1$.

Let $L_0=0$ and let $L_k$ be the number left immediately after the $k$th departure, counting departures separately in service order even when they occur at the same time. The number $K$ served during the first busy period and its duration $P$ satisfy

$$
K=\inf\{k\ge1:L_k=0\},\qquad \mathbb E K < \infty,
\qquad P=\sum_{r=1}^K B_r,\qquad \mathbb E P < \infty.
$$

In particular $B_1=0$ gives $K=1$ and $P=0$.

The two streams

$$
\bigl(N(P+u)-N(P)\bigr)_{u\ge0},\qquad (B_{K+r})_{r\ge1}
$$

have their original joint product law and are jointly independent of the observed busy history. That history consists of $K$, $P$, the services $B_1,\ldots,B_K$ and the stopped arrival path $N(t\wedge P)$, $t\ge0$. It does not reveal $B_{K+1}$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)

## Proof depends on

- [Positive recurrence and the empty state of the M/G/1 departure chain](departure-chain-stability/positive-recurrence-and-empty-state-of-the-mg1-departure-chain.md): the first positive return to zero has finite mean.
- [Integrability of the stopped sum in Wald's equation](../../martingales/wald-s-equations/wald-s-equation/wald-integrable-stopped-sum.md): whether the busy period reaches customer $r$ is determined without knowing $B_r$.
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): for the restart, reveal only the first $k$ services and the arrival history up to the current time.
- [Restart of a Poisson process at a stopping time](../../point-processes/poisson-processes/restart-at-a-stopping-time.md): for each fixed $k$ the time $S_k=B_1+\cdots+B_k$ is known from the revealed services. On $\{K=k\}$ the empty time is $S_k$.

## Sources

The return and joint restart statements are derived here. For the busy and idle period conventions:

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.6, p. 37 (not read; unverified).
