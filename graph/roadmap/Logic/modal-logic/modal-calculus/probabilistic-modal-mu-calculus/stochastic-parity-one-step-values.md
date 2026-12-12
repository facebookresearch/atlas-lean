# One-step value equations for stochastic parity games

Let $E(s)$ denote the successors of $s$ in a turn-based stochastic parity game, with terminal reward $R$ and Nature distributions $\pi_s$. Both its lower value function and its upper value function are fixed points of the same one-step operator. Explicitly, either value function $v:S\to[0,1]$ satisfies

$$
v(s)=\begin{cases}
R(s), & E(s)=\varnothing,\\
\sup_{t\in E(s)}v(t), & E(s)\ne\varnothing\text{ and }s\in S_1,\\
\inf_{t\in E(s)}v(t), & E(s)\ne\varnothing\text{ and }s\in S_2,\\
\displaystyle\sum_{t\in E(s)}\pi_s(t)v(t), & s\in S_N.
\end{cases}
$$

This does not assert that the two fixed points coincide. Removing a finite prefix of a completed path does not affect its payoff. After the first move, restrict a strategy to histories with that prefix; conversely, continuation strategies selected separately for each successor can be combined because the observed successor is part of the history. At a Nature state, decompose the expectation over the countable disjoint cylinders of first successors. Approximate strategies suffice in both directions, so the extrema at player states need not be attained.

## Depends on

- [Lower and upper values of a stochastic parity game](stochastic-parity-game-values.md)

## Proof depends on

- [Dropping a finite prefix preserves the largest infinitely recurring priority](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/parity-condition-on-infinite-sequences/is-max-inf-occ-drop-iff.md): for infinite paths; the final state, and hence the terminal reward, is unchanged for finite paths.

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), Proposition 4.19 and its proof, pp. 9–11, especially Eq. (4.1) and Fig. 2.
