# Undecidability of goal-state reachability for QOMDPs

Given a goal QOMDP with specified initial density matrix $\rho_0$ and absorbing goal density matrix $\rho_g$, no algorithm decides whether there exist a policy $\pi$ and a finite integer $n\ge0$ such that

$$
\Pr_{\rho_0}^{\pi}(\rho_n=\rho_g)=1.
$$

The policy is deterministic and stationary: it assigns one action to each current quantum state, which the controller tracks from its observations. The time bound may depend on the instance and policy, but is one bound for all outcomes; merely approaching probability one as $n$ tends to infinity is not the question. The instances used in the proof are the goal processes constructed from quantum measurement occurrence instances.

## Depends on

- [Goal quantum observable Markov decision processes](goal-qomdp.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reduction from measurement occurrence to quantum goal reachability](qmop-reachability-reduction.md)
- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Definition 2 and Section IV.A, Theorems 2 and 10.
