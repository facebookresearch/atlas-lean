# Checking a stationary policy on a finite MDP support graph

A fully observable finite MDP has state set $S$, action set $A$, initial state $s_0$ and absorbing goal $g$. The finite input gives the possible successors $E(s,a)=\{t\in S:T(s,a,t)>0\}$ for every state $s$ and action $a$, where $T$ denotes the transition probabilities. Exact rational transition tables are another way to supply these supports. A deterministic stationary policy $\pi:S\to A$ selects a graph: its edges out of $s$ go to the states of $E(s,\pi(s))$.

## Expansion

The finite-state step of the classical reachability proof asks whether a policy admits a single finite bound $n\ge0$ by which the goal is reached with probability one from $s_0$. To complete the policy test, justify the treatment of cycles reachable **outside** the goal, separately from the self-loop forced by absorption at $g$. The test must also cover $s_0=g$.

## Depends on

- [Markov decision process](../../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/mdp.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section II.A, Definition 2 and the following policy convention; Section IV.B, the finite-state policy test in the proof of Theorem 14.
