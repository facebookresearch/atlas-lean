# Quantum observable Markov decision processes

The controller chooses a measurement, observes its outcome and updates the quantum state. Can it reach a specified absorbing goal with probability one by some finite time? This is undecidable in the quantum model, but decidable for a finite classical POMDP with an observable absorbing goal.

## Quantum goal reachability

- [Goal quantum observable Markov decision processes](goal-qomdp.md)
- [The measurement-occurrence construction](qmop-construction.md)
- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)
- [From a killing word to a stationary quantum policy](stationary-policy-from-killing-word.md)
- [Reduction from measurement occurrence to quantum goal reachability](qmop-reachability-reduction.md)
- [Undecidability of goal-state reachability for QOMDPs](quantum-goal-reachability-undecidable.md)

## Classical goal reachability

- [The binary probability MDP of a goal POMDP](binary-probability-mdp.md)
- [Support of a classical belief update](belief-support-update.md)
- [Goal reachability in the belief and binary probability MDPs](support-reachability-equivalence.md)
- [Checking a stationary policy on a finite MDP support graph](finite-mdp-goal-reachability.md)
- [Decidability of goal-state reachability for POMDPs](classical-goal-reachability-decidable.md)

## A different policy question

For a reward model, policy existence instead asks whether a policy attains at least a specified expected value from the start over a given horizon. Barry, Barry and Aaronson report the same complexity for classical POMDPs and QOMDPs: PSPACE-complete for a polynomial horizon and undecidable for an infinite horizon. These are not claims about a finite time bound for reaching a goal.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Definition 1, Sections II.B and III.B (reward-based policy existence), and Theorems 10 and 14 (goal reachability).
