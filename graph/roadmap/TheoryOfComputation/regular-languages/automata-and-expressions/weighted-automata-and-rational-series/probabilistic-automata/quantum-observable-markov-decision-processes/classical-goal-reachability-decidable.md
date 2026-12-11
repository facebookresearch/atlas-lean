# Decidability of goal-state reachability for POMDPs

Consider a finite POMDP with initial belief $b_0$ and goal state $g$. The finite input supplies the support of $b_0$, the positive-probability successors for each state and action, and the positive-probability observations for each successor and action. For example, the initial, transition and observation tables may be given as exact rational probabilities. Under every action, $g$ stays at $g$ with probability one. A distinguished observation is emitted with probability one at $g$ and with probability zero in every other state.

It is decidable whether there exist a deterministic stationary belief policy $\pi$ and a finite integer $n\ge0$ such that, starting from $b_0$, the process is at $g$ with probability one at time $n$. Such a policy chooses one action for each current belief, not for each hidden state. By the support reduction, the existence question is equivalent to the same question for a deterministic stationary policy on the binary support vectors.

## Depends on

- [Finite POMDPs](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Goal reachability in the belief and binary probability MDPs](support-reachability-equivalence.md)
- [Checking a stationary policy on a finite MDP support graph](finite-mdp-goal-reachability.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): the convention after Definition 2, Section II.B (observable absorbing goal), and Section IV.B, Definition 7, Lemmas 12–13 and Theorem 14.
