# Quantum observable Markov decision processes

The controller chooses a measurement, observes its outcome and updates the quantum state. Barry, Barry and Aaronson state in Theorems 10 and 14 that reaching an absorbing goal with probability one by a common finite time is undecidable for goal QOMDPs but decidable for finite classical POMDPs with an observable absorbing goal.

## Quantum goal reachability

- [Goal quantum observable Markov decision processes](goal-qomdp.md)
- [The measurement-occurrence construction](qmop-construction.md)
- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)
- [A successful stationary quantum policy yields an impossible measurement word](qmop-reachability-reduction.md)
- [Time-dependent replay of an impossible measurement word](qmop-killing-word-replay.md)

## Classical goal reachability

The qualitative input consists of the positive entries of the initial belief, transition tables, and observation tables. These supports may be supplied directly or read from exact rational tables. The policies being compared are deterministic and stationary on beliefs or on their supports.

- [The binary probability MDP of a goal POMDP](binary-probability-mdp.md)
- [Support of a classical belief update](belief-support-update.md)
- [Goal reachability in the belief and binary probability MDPs](support-reachability-equivalence.md)

## A different policy question

For a reward model, policy existence instead asks whether a policy attains at least a specified expected value from the start over a given horizon. Barry, Barry and Aaronson report the same complexity for classical POMDPs and QOMDPs: PSPACE-complete for a polynomial horizon and undecidable for an infinite horizon. These are not claims about a finite time bound for reaching a goal.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Definition 1, Sections II.B and III.B (reward-based policy existence), and Theorems 10 and 14 (goal reachability).
