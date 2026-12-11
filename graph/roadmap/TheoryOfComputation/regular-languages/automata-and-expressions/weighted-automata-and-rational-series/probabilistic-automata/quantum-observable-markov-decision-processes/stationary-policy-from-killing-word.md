# From a killing word to a stationary quantum policy

In the measurement-occurrence construction $Q(K)$, a *killing word* is a nonempty sequence $i_1,\ldots,i_\ell$ of measurement indices for which $K_{i_\ell}\cdots K_{i_1}=0$. The forward direction of the reduction first uses a time-dependent policy that replays the word. The required policy, however, assigns a single action to each current density matrix.

## Expansion

Account for a repeated non-goal state along the replay: the same density matrix cannot be assigned two different next actions by a stationary policy. In particular, the shortest-word approach requires a proof that the non-goal states before its successive actions are distinct, and that the resulting state-to-action assignment reaches the goal by a single finite time. This is the stationarity step, not the calculation of the probability of surviving a fixed action sequence.

## Depends on

- [The measurement-occurrence construction](qmop-construction.md)

## Proof depends on

- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Definition 4 and the forward direction of Theorem 10 (time-dependent replay and the passage to a state-dependent policy).
