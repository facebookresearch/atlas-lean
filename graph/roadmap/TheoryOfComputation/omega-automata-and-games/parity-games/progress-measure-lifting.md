# Progress measure lifting solves parity games

Let $G$ be a finite [parity game](parity-game.md) with $n$ positions and $m$ moves whose priorities are exactly the values $0, 1, \dots, d - 1$ for some $d \ge 2$: each of them is the priority of some position. Player Even wins an infinite play when the largest priority occurring infinitely often is even. For each odd priority $i$ let $n_i$ be the number of positions of priority $i$, let $M_G$ be the set of tuples $(m_i)_{i \text{ odd}}$ with $0 \le m_i \le n_i$, together with a top element $\top$, and let game parity progress measures, the lifts $\mathrm{Lift}(\cdot, v)$ and the least game parity progress measure $\rho^*$ be as in [the least game parity progress measure](least-game-parity-progress-measure.md).

*Progress measure lifting* starts from the map that gives every position the tuple $(0, \dots, 0)$ and, as long as some position $v$ has $\rho \sqsubset \mathrm{Lift}(\rho, v)$, that is, $\rho \sqsubseteq \mathrm{Lift}(\rho, v)$ and $\rho \ne \mathrm{Lift}(\rho, v)$, replaces the current map $\rho$ by $\mathrm{Lift}(\rho, v)$ for such a $v$.

**Theorem.** Whichever positions it lifts, the procedure stops with $\rho^*$, so it computes Even's [winning region](winning-region.md), the positions $v$ with $\rho^*(v) \ne \top$, and a positional strategy for Even that wins from every position of it. Each position is lifted at most $N$ times, where $N$ is the number of tuples in $M_G$, and

$$N = \prod_{i < d,\ i \text{ odd}} (n_i + 1) \le \left(\frac{n}{\lfloor d/2 \rfloor}\right)^{\lfloor d/2 \rfloor},$$

since every priority occurs.

## Remarks

The source's claims beyond the statement above. Theorem 11 (p. 296): "Given a parity game, procedure ProgressMeasureLifting computes winning sets for both players and a winning strategy for player $\Diamond$ from her winning set; it works in space $O(dn)$, and its running time is $O\bigl(dm \cdot (n/\lfloor d/2 \rfloor)^{\lfloor d/2 \rfloor}\bigr)$, where $n$ is the number of vertices, $m$ is the number of edges, and $d$ is the maximum priority in the parity game." Proof of Theorem 11 (p. 297): "The $\mathrm{Lift}(\cdot, v)$ operator, for every $v \in V$, can be implemented to work in time $O(d \cdot \text{out-deg}(v))$, where $\text{out-deg}(v)$ is the out-degree of $v$." Section 1 (p. 290): "In order to determine the winner in an infinite play we check the parity of the lowest priority occurring infinitely often in the play: if it is even then player $\Diamond$ wins, otherwise player $\Box$ is the winner."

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
