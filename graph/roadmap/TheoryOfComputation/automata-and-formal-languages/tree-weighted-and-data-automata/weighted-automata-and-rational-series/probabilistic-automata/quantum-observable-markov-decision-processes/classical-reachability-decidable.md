# Goal-state reachability is decidable for classical POMDPs

**Theorem (Barry, Barry and Aaronson).** For a finite classical goal POMDP, it is decidable
whether some stationary policy on beliefs reaches the goal belief with probability one within
a common finite number of steps from the initial belief.

The input gives the transition and observation tables and the initial distribution, with exact
probabilities for which zero can be tested. The goal state $g$ is absorbing under every action.
One distinguished observation is certain at $g$ and impossible elsewhere. The goal belief assigns
probability one to $g$. The policy chooses an action from the current belief, not from the hidden
state. The time bound is existential, not part of the input.

## Depends on

- [The belief-support MDP of a classical goal POMDP](belief-support-mdp.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Passing to belief supports preserves finite-time goal reachability](support-reachability.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), Definition 2, §II.B (the goal observation), §IV.B, Definition 7 and Theorem 14, pp. 2–4, 10 and 12.
