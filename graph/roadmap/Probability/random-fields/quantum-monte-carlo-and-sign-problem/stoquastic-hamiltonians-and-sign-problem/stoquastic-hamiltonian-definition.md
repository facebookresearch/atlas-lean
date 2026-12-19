# Stoquastic and termwise stoquastic Hamiltonians

A Hermitian Hamiltonian is stoquastic in a fixed orthonormal basis if every off-diagonal matrix element is real and nonpositive, ensuring that its imaginary-time semigroup is entrywise nonnegative and free of sign interference.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space equipped with a fixed orthonormal basis $\mathcal{B} = \{|x\rangle : x \in \Omega\}$ (typically the computational product basis $\{|0\rangle, |1\rangle\}^{\otimes n}$ on $n$ qubits). A Hermitian operator $H = H^\dagger$ on $\mathcal{H}$ is **stoquastic with respect to $\mathcal{B}$** if every off-diagonal matrix element in $\mathcal{B}$ is real and nonpositive:

$$
\langle x | H | y \rangle \in (-\infty, 0] \qquad \text{for all } x, y \in \Omega \text{ with } x \ne y.
$$

Because $H$ is Hermitian, all diagonal entries $\langle x | H | x \rangle$ are automatically real, so every stoquastic Hamiltonian is a real symmetric matrix in $\mathcal{B}$ with nonpositive off-diagonal entries (equivalently, $-H$ is a Metzler matrix). A local Hamiltonian decomposition $H = \sum_{a=1}^m H_a$ is **termwise stoquastic** with respect to $\mathcal{B}$ if each local term $H_a$ is individually stoquastic with respect to $\mathcal{B}$. Stoquasticity is strictly basis-dependent: conjugating $H$ by a unitary $U$ can create or remove positive off-diagonal entries.

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](../qmc-worldline-and-projector-algorithms/quantum-partition-function-and-thermal-expectations.md)
- [Hamiltonian of a list of 2-local terms](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](../qmc-worldline-and-projector-algorithms/quantum-partition-function-and-thermal-expectations.md)
- [Hamiltonian of a list of 2-local terms](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/hamiltonian.md)

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira, and B. M. Terhal, *The complexity of stoquastic local Hamiltonian problems*, Quantum Information & Computation 8(5) (2008), 361–385, §2, [QIC](https://dl.acm.org/doi/10.5555/2011772.2011773), [arXiv:quant-ph/0606140](https://arxiv.org/abs/quant-ph/0606140).
- S. Bravyi and B. Terhal, *Complexity of stoquastic frustration-free Hamiltonians*, SIAM Journal on Computing 39(4) (2009), 1462–1485, §2, [DOI:10.1137/08072689X](https://doi.org/10.1137/08072689X).
