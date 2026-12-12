# Progress measure lifting solves parity games

Let $G$ be a finite [parity game](parity-game.md) with $n$ positions and $m$ moves whose priorities are exactly the values $0, 1, \dots, d - 1$ for some $d \ge 2$: each of them is the priority of some position, so that $d \le n$. Player Even wins an infinite play when the largest priority occurring infinitely often is even. For each odd priority $i$ let $n_i$ be the number of positions of priority $i$, let $M_G$ be the set of tuples $(m_i)_{i \text{ odd}}$ with $0 \le m_i \le n_i$, together with a top element $\top$, and let game parity progress measures, the lifts $\mathrm{Lift}(\cdot, v)$ and the least game parity progress measure $\rho^*$ be as in [the least game parity progress measure](least-game-parity-progress-measure.md).

*Progress measure lifting* starts from the map that gives every position the tuple $(0, \dots, 0)$ and, as long as some position $v$ has $\rho \ne \mathrm{Lift}(\rho, v)$, replaces the current map $\rho$ by $\mathrm{Lift}(\rho, v)$ for such a $v$.

**Theorem.** Whichever positions it lifts, the procedure stops with $\rho^*$, so it computes Even's [winning region](winning-region.md), the positions $v$ with $\rho^*(v) \ne \top$, and a positional strategy for Even that wins from every position of it. Each position is lifted at most $N$ times, where $N$ is the number of tuples in $M_G$, and

$$N = \prod_{i < d,\ i \text{ odd}} (n_i + 1) \le \left(\frac{n}{\lfloor d/2 \rfloor}\right)^{\lfloor d/2 \rfloor},$$

since every priority occurs. The lift at $v$ can be implemented in time $O(d \cdot \mathrm{outdeg}(v))$, where $\mathrm{outdeg}(v)$ is the number of moves from $v$, so the procedure runs in space $O(d n)$ and in time

$$O\left(d\, m \left(\frac{n}{\lfloor d/2 \rfloor}\right)^{\lfloor d/2 \rfloor}\right).$$

A finite parity game whose least priority is even and which has a position of odd priority is therefore solved within these bounds by running the procedure on its [compression](winner-preserving-priority-compression.md), which has the same winning regions and winning strategies and whose priorities are exactly $0, 1, \dots, d - 1$ for some $d$ with $2 \le d \le n$.

These are Jurdziński's progress measures with the order of priorities reversed: replacing each priority $p$ by $D - p$, where $D$ is whichever of $d - 1$ and $d$ is even, turns the least-priority condition of the source into the largest-priority condition used here and keeps the number $\lfloor d/2 \rfloor$ of odd priorities.

## Depends on

- [Parity game](parity-game.md)
- [Winning region of a parity game](winning-region.md)
- [The least game parity progress measure gives the winning region](least-game-parity-progress-measure.md)
- [Winner-preserving compression of parity-game priorities](winner-preserving-priority-compression.md)

## Proof depends on

- [Reversing priorities exchanges the min-parity and max-parity conditions](../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md)

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, Section 4: the procedure ProgressMeasureLifting and Theorem 11 with its proof
