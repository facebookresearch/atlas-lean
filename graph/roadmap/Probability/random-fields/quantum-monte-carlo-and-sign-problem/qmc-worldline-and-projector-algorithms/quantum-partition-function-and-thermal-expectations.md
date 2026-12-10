# Finite-dimensional quantum partition function and thermal expectations

For a Hermitian Hamiltonian $H$ on a finite-dimensional Hilbert space $\mathcal{H}$ and inverse temperature $\beta > 0$, the quantum partition function $Z(\beta) = \operatorname{Tr}(e^{-\beta H})$ normalizes the Gibbs density operator $\rho_\beta = e^{-\beta H}/Z(\beta)$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space with $\dim(\mathcal{H}) \ge 1$, let $H = H^\dagger$ be a Hermitian linear operator on $\mathcal{H}$ with real eigenvalues $E_0 \le E_1 \le \dots \le E_{d-1}$, and let $\beta > 0$. The **quantum canonical partition function** and **Helmholtz free energy** are

$$
Z(\beta) := \operatorname{Tr}\bigl(e^{-\beta H}\bigr) = \sum_{j=0}^{d-1} e^{-\beta E_j} > 0, \qquad F(\beta) := -\frac{1}{\beta} \log Z(\beta).
$$

For a system of $N \ge 1$ lattice spins, the free energy per site is $f(\beta) := F(\beta) / N$. The **quantum Gibbs (thermal) state** is the positive-definite unit-trace density operator $\rho_\beta := e^{-\beta H} / Z(\beta)$, and the **thermal expectation** of any observable $A \in \mathcal{L}(\mathcal{H})$ is $\langle A \rangle_\beta := \operatorname{Tr}(A e^{-\beta H}) / Z(\beta)$.

## Depends on

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)

## Proof depends on

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, World Scientific (1999; originally W. A. Benjamin 1969), Chapter 2 and Chapter 7, [DOI:10.1142/4090](https://doi.org/10.1142/4090).
- F. Becca and S. Sorella, *Quantum Monte Carlo Approaches for Correlated Systems*, Cambridge University Press (2017), Chapter 1, [DOI:10.1017/9781316417041](https://doi.org/10.1017/9781316417041).
