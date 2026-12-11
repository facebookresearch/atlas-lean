# Decidability of finite-step goal reachability in a finite MDP

Let a fully observable MDP have finite state and action sets, a specified starting state $s_0$ and a goal $g$ which is absorbing under every action. It is decidable whether some stationary policy $\pi$ and some finite integer $n\ge0$ satisfy $\Pr_{s_0}^\pi(s_n=g)=1$, where $s_n$ denotes the state after $n$ steps. The decision uses only which transition probabilities are positive.

## Depends on

- [Markov decision process](../../../../../../ComputerScience/heuristic-search-and-planning/value-iteration/mdp.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section II.A, Definition 2 and the stationary-policy convention following it; Section IV.B, finite-state MDP decision step in the proof of Theorem 14.
