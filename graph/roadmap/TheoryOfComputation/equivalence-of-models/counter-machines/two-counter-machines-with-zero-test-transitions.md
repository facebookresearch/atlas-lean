# Two-counter machines with increment, decrement and zero-test transitions

A *two-counter machine* $\mathcal M = (Q, q_0, \delta)$ has a finite set $Q$ of states, an initial state $q_0 \in Q$ and a transition relation $\delta \subseteq Q \times \Gamma \times Q$ over the instructions $\Gamma = \{\mathrm{inc}(j), \mathrm{dec}(j), \mathrm{zero}(j) : j = 1, 2\}$. It is *deterministic* if every state $q$ has either no outgoing transition, or exactly one, of the form $(q, \mathrm{inc}(j), q')$, or exactly two, of the forms $(q, \mathrm{zero}(j), q_1)$ and $(q, \mathrm{dec}(j), q_2)$ with the same $j$.

A *configuration* $(q, i_1, i_2) \in Q \times \mathbb N \times \mathbb N$ records the state and the values of the two counters. A configuration $(q', i'_1, i'_2)$ is a *successor* of $(q, i_1, i_2)$ if $\delta$ contains a transition $(q, \gamma, q')$ such that the counter $j$ named by $\gamma$ satisfies $i'_j = i_j + 1$ when $\gamma = \mathrm{inc}(j)$, $i'_j = i_j - 1$ when $\gamma = \mathrm{dec}(j)$, which requires $i_j \ge 1$, and $i_j = i'_j = 0$ when $\gamma = \mathrm{zero}(j)$, while the other counter keeps its value. A *computation* of $\mathcal M$ is a sequence of configurations that starts at $(q_0, 0, 0)$, in which every later configuration is a successor of the one before it, and which is infinite unless its last configuration has no successor. A machine *halts* if it has a finite computation.

## Remarks

The source's claims beyond the statement above.

A deterministic machine has exactly one computation (p. 27).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: Section 4.3, pp. 26–27 (two-counter machines, determinism, configurations, successors, computations and the halting problem).
