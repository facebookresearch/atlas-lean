# Goal reachability in the belief and binary probability MDPs

Let $P$ be a finite goal POMDP with an absorbing goal $g$ announced by an observation that occurs at $g$ with certainty and nowhere else. Write $M(P)$ for the belief MDP starting at the initial belief $b_0$, and $D(P)$ for the binary probability MDP starting at its support indicator.

There exists a policy in $M(P)$ that reaches the point mass at $g$ with probability one by some finite time if and only if there exists a policy in $D(P)$ that reaches the indicator of $\{g\}$ with probability one by some finite time. Both policies are deterministic and stationary: the first chooses one action for each belief, the second one action for each binary support vector. The equivalence is about existence of policies, not equality of path probabilities.

## Depends on

- [The binary probability MDP of a goal POMDP](binary-probability-mdp.md)
- [Belief update](../../../../../../ComputerScience/heuristic-search-and-planning/partially-observable-planning/belief-update.md)

## Proof depends on

- [Support of a classical belief update](belief-support-update.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.B, Lemmas 12 and 13 (the two implications).
