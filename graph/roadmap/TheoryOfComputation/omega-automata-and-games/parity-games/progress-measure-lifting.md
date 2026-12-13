# Progress measure lifting solves parity games

Let $G$ be a finite [parity game](parity-game.md) with $n$ positions and $m$ moves whose priorities are exactly the values $0, 1, \dots, d - 1$ for some $d \ge 2$: each of them is the priority of some position. Player Even wins an infinite play when the largest priority occurring infinitely often is even. For each odd priority $i$ let $n_i$ be the number of positions of priority $i$, let $M_G$ be the set of tuples $(m_i)_{i \text{ odd}}$ with $0 \le m_i \le n_i$, together with a top element $\top$, and let game parity progress measures, the lifts $\mathrm{Lift}(\cdot, v)$ and the least game parity progress measure $\rho^*$ be as in [the least game parity progress measure](least-game-parity-progress-measure.md).

*Progress measure lifting* starts from the map that gives every position the tuple $(0, \dots, 0)$ and, as long as some position $v$ has $\rho \sqsubset \mathrm{Lift}(\rho, v)$, that is, $\rho \sqsubseteq \mathrm{Lift}(\rho, v)$ and $\rho \ne \mathrm{Lift}(\rho, v)$, replaces the current map $\rho$ by $\mathrm{Lift}(\rho, v)$ for such a $v$.

**Theorem.** Whichever positions it lifts, the procedure stops with $\rho^*$, so it computes Even's [winning region](winning-region.md), the positions $v$ with $\rho^*(v) \ne \top$, and a positional strategy for Even that wins from every position of it. Each position is lifted at most $N$ times, where $N$ is the number of tuples in $M_G$, and

$$N = \prod_{i < d,\ i \text{ odd}} (n_i + 1) \le \left(\frac{n}{\lfloor d/2 \rfloor}\right)^{\lfloor d/2 \rfloor},$$

since every priority occurs.

## Remarks

Here $d$ is the number of priorities, each of which occurs, so the largest one is $d - 1$; the source calls $d$ the maximum priority, and with the priorities $\{0, 1\}$ that reading would make $\lfloor d/2 \rfloor = 0$. In the notation above, for a game with $n$ positions and $m$ moves, Theorem 11 (p. 296) also gives the winning set of the other player, a space bound $O(dn)$ and the running time $O\bigl(dm\,(n/\lfloor d/2\rfloor)^{\lfloor d/2\rfloor}\bigr)$. The running time uses that a single lift at a vertex takes time proportional to $d$ times its out-degree (proof of Theorem 11, p. 297). The source decides a play by the least priority occurring infinitely often, which must be even for its first player to win (Section 1, p. 290); the statement above uses the largest priority instead, and the page on reversing priorities below translates between the two.

## Depends on

- [Parity game](parity-game.md)
- [Winning region of a parity game](winning-region.md)
- [The least game parity progress measure gives the winning region](least-game-parity-progress-measure.md)
- [Positional strategy in a parity game](positional-strategy.md)
- [Winning strategy from a position](wins-from.md)

## Proof depends on

- [Reversing priorities exchanges the min-parity and max-parity conditions](../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md)

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, Section 1 (the winner of a play, p. 290) and Section 4: the procedure ProgressMeasureLifting and Theorem 11 with its proof (pp. 296–297)
