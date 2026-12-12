# The least game parity progress measure gives the winning region

Let $G$ be a finite [parity game](parity-game.md) with priorities in $\{0, \dots, d - 1\}$, where player Even wins an infinite play when the largest priority occurring infinitely often is even. For each odd priority $i$ let $n_i$ be the number of positions of priority $i$, and let $M_G$ be the set of tuples $(m_i)_{i \text{ odd}}$ with $0 \le m_i \le n_i$, together with a top element $\top$; tuples are ordered lexicographically starting from the largest index, and $\top$ is above every tuple. For a priority $p$, the truncation $x|_p$ of a tuple keeps the components with index at least $p$, compared in the same way, and $\top|_p = \top$ is above every truncated tuple. A *game parity progress measure* is a map $\rho$ from positions to $M_G$ such that every position of Even has some successor $w$, and every position of Odd has all successors $w$, along which $\rho$ *progresses* from $v$: $\rho(v)|_{p(v)} \ge \rho(w)|_{p(v)}$, strictly if $p(v)$ is odd, unless $\rho(v) = \top$.

Order the maps from positions to $M_G$ pointwise: $\rho \sqsubseteq \rho'$ when $\rho(v) \le \rho'(v)$ for every position $v$. For a map $\rho$ and a move from $v$ to $w$, let $\mathrm{Prog}(\rho, v, w)$ be the least $m \in M_G$ such that $m = \top$ or $m|_{p(v)} \ge \rho(w)|_{p(v)}$, strictly if $p(v)$ is odd. The *lift* $\mathrm{Lift}(\rho, v)$ agrees with $\rho$ at every position other than $v$, and gives $v$ the value

$$\max\Bigl(\rho(v), \min_{w} \mathrm{Prog}(\rho, v, w)\Bigr) \text{ if Even owns } v, \qquad \max\Bigl(\rho(v), \max_{w} \mathrm{Prog}(\rho, v, w)\Bigr) \text{ if Odd owns } v,$$

where $w$ ranges over the successors of $v$.

**Theorem.**

1. Each lift $\rho \mapsto \mathrm{Lift}(\rho, v)$ is monotone for $\sqsubseteq$, and a map $\rho$ is a game parity progress measure if and only if $\mathrm{Lift}(\rho, v) \sqsubseteq \rho$ for every position $v$.
2. Hence $G$ has a $\sqsubseteq$-least game parity progress measure $\rho^*$, the least map fixed by every lift.
3. The positions $v$ with $\rho^*(v) \ne \top$ are exactly Even's [winning region](winning-region.md).
4. Choosing at every position $v$ of Even with $\rho^*(v) \ne \top$ a successor along which $\rho^*$ progresses defines a positional strategy for Even that wins from every position of her winning region.

The maps from positions to $M_G$ form a finite complete lattice under $\sqsubseteq$, so part 2 follows from part 1 by the Knaster–Tarski theorem; since $\rho \sqsubseteq \mathrm{Lift}(\rho, v)$ always holds, the simultaneous pre-fixed points of the lifts are their simultaneous fixed points. In part 3, a [small game parity progress measure](small-game-parity-progress-measures.md) that is $\top$ exactly outside the winning region lies above $\rho^*$, so the winning region is contained in the positions where $\rho^*$ is not $\top$; conversely, the strategy of part 4 wins from those positions by [the progress-measure strategy theorem](progress-measures-give-winning-strategies-in.md).

These are Jurdziński's progress measures with the order of priorities reversed: replacing each priority $p$ by $D - p$ for an even $D \ge d - 1$ turns the least-priority condition of the source into the largest-priority condition used here.

## Depends on

- [Parity game](parity-game.md)
- [Winning region of a parity game](winning-region.md)

## Proof depends on

- [Small game parity progress measures witness the winning region](small-game-parity-progress-measures.md)
- [Progress measures give winning strategies in parity games](progress-measures-give-winning-strategies-in.md)
- [Reversing priorities exchanges the min-parity and max-parity conditions](../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md)

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, Section 4: the order $\sqsubseteq$, the operators $\mathrm{Lift}(\cdot, v)$, Propositions 9 and 10, the least game parity progress measure by the Knaster–Tarski theorem, and the first paragraph of the proof of Theorem 11; Corollary 7 (the strategy) and the definition of $\mathrm{Prog}$ before Definition 6
