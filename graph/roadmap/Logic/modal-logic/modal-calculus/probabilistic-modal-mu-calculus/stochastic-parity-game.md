# Turn-based stochastic parity game

A turn-based stochastic parity game has a directed arena $(S,E)$, with the state set partitioned into $S_1$ (Player 1), $S_2$ (Player 2) and $S_N$ (Nature). There is no size restriction on $S$ or on the successor set $E(s)$ of a player state. At each Nature state $s$ the probability mass function $\pi_s$ on $S$ has support exactly $E(s)$, so these successor sets are nonempty and at most countable. A state with no successor is terminal.

A parity structure is a priority assignment $\mathrm{Pr}:S\to\mathbb{N}$ with finite image and a reward assignment $R:S_t\to[0,1]$ on the set $S_t$ of terminal states. A completed path is an infinite path in $(S,E)$ or a finite path that ends at a terminal state. The payoff $\Phi$ to Player 1 on a completed path is $R(s)$ if the path ends at a terminal state $s$. On an infinite path it is the indicator that the sequence of priorities satisfies the [even max-parity condition](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/parity-condition-on-infinite-sequences/parity-even.md). The space of completed paths has the topology with basic opens given by all paths extending a given finite history. The payoff is Borel for this topology.

## Depends on

- [Even max-parity condition](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/parity-condition-on-infinite-sequences/parity-even.md)

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), §2, Definition 2.1, pp. 3–4 (distributions); §4, opening and Definitions 4.1–4.3, pp. 6–7 (arena and Borel payoff); Definitions 4.15–4.17, p. 9 (parity structure and its payoff).
