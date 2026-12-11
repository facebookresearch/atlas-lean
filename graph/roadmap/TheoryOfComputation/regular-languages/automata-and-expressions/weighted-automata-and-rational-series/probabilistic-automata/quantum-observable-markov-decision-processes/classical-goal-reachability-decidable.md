# Decidability of goal-state reachability for POMDPs

Consider a finite POMDP with specified initial belief $b_0$ and goal state $g$. Under every action, $g$ stays at $g$ with probability one. A distinguished observation is emitted with probability one at $g$ and with probability zero in every other state.

It is decidable whether there exist a policy and a finite integer $n\ge0$ such that, starting from $b_0$, the process is at $g$ with probability one at time $n$. The agent chooses actions from its observations, not from the hidden state. The decision procedure reduces this question to finite-step reachability in the finite MDP of belief supports.

## Depends on

- [Finite POMDPs](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Goal reachability in the belief and binary probability MDPs](support-reachability-equivalence.md)
- [Decidability of finite-step goal reachability in a finite MDP](finite-mdp-goal-reachability.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section II.B (observable absorbing goal) and Section IV.B, Theorem 14.
