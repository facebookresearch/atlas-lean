# Reduction from measurement occurrence to quantum goal reachability

Let $K_1,\ldots,K_m$ be the Kraus matrices of an instance of the quantum measurement occurrence problem, and construct $Q(K)$ with initial state $\rho_0=I_{d+1}/(d+1)$ and absorbing goal $\rho_g=ee^\dagger$, where $d$ is the dimension of the original measurement and $e$ is the last standard basis vector in the enlarged space.

There is a policy for $Q(K)$ and a finite time $n$ at which the state is $\rho_g$ with probability one if and only if there is a nonempty finite sequence of outcome indices $i_1,\ldots,i_\ell$ such that

$$
K_{i_1}^\dagger\cdots K_{i_\ell}^\dagger K_{i_\ell}\cdots K_{i_1}=0.
$$

The right-hand side is the measurement occurrence question: can a finite outcome sequence be impossible even from a full-rank input state?

## Depends on

- [The measurement-occurrence construction](qmop-construction.md)
- [Quantum measurement occurrence is undecidable for nine outcomes in dimension 15](../../../../../../QuantumInformation/quantum-foundations/quantum-measurement-occurrence/quantum-measurement-occurrence-is-undecidable.md)

## Proof depends on

- [Goal branches and policy paths in the measurement-occurrence construction](qmop-policy-paths.md)

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section IV.A, Definition 4 and the equivalence proved in Theorem 10.
