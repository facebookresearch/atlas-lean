# Goal quantum observable Markov decision processes

A *goal QOMDP* consists of a finite-dimensional Hilbert space $H$, a finite set of observations $\Omega=\{o_1,\ldots,o_m\}$, a finite set of actions, an initial density matrix $\rho_0$ and a goal density matrix $\rho_g$ on $H$. For each action $a$ there is one Kraus matrix $A_i^a$ per observation, with $\sum_{i=1}^m (A_i^a)^\dagger A_i^a=I_H$. The dagger denotes the adjoint. On taking $a$ in state $\rho$, the controller observes $o_i$ with probability $p_i=\operatorname{Tr}(A_i^a\rho(A_i^a)^\dagger)$. When $p_i>0$, the new state is

$$
N(\rho,a,o_i)=\frac{A_i^a\rho(A_i^a)^\dagger}{p_i}.
$$

The goal is absorbing: for every action and every outcome of positive probability at $\rho_g$, the new state is $\rho_g$. The controller knows the initial state and can track the current density matrix from its actions and observations. The goal model has no reward function or discount factor.

## Depends on

- [Density matrices, pure states and reduced states](../../../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Quantum channel](../../../../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Positive-operator-valued measurements and the Born rule](../../../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, “Quantum partially observable Markov decision processes,” [*Physical Review A* **90**, 032311 (2014)](https://doi.org/10.1103/PhysRevA.90.032311). Numbering of [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2): Section III.A, Definition 3 and the goal QOMDP following it.
