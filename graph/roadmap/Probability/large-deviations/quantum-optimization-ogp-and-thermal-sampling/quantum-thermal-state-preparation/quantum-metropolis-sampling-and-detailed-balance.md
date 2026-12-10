# Quantum Metropolis sampling channel and thermal invariance

Quantum Metropolis sampling lifts the classical Metropolis–Hastings update to noncommuting quantum Hamiltonians via energy phase estimation, coherent Metropolis acceptance, and a coherent rejection-recovery map that preserves the exact quantum Gibbs state $\sigma_\beta$.

Let $H = \sum_i E_i |\psi_i\rangle\langle\psi_i|$ be a finite-dimensional Hermitian Hamiltonian at inverse temperature $\beta > 0$ with Gibbs state $\sigma_\beta = e^{-\beta H}/Z(\beta)$, and let $\{C_k\}_{k=1}^K$ be a symmetric set of unitary proposal moves (for each $C_k$, $C_k^\dagger$ occurs with equal selection probability $p_k$). Given exact (idealized) energy registers, one step of the **quantum Metropolis channel** $\mathcal{M}_\beta$ maps an energy eigenstate $|\psi_i\rangle$ by:

1. Selecting a random proposal $C_k$, producing energy transition weights $q_{i \to j}^{(k)} = |\langle \psi_j | C_k | \psi_i \rangle|^2$.
2. Applying quantum phase estimation and a coherent acceptance rotation with Metropolis probability $f_{ij} = \min(1, e^{-\beta(E_j - E_i)})$, accepting the transition to $|\psi_j\rangle$ when the acceptance flag measures $1$.
3. Upon rejection (flag $0$), applying a coherent Marriott–Watrous amplification/reflection recovery map that restores the state to the original energy eigenspace $E_i$ with probability tending to $1$ (with degenerate energies, ensuring only return to the same energy subspace).

Because $q_{i \to j}^{(k)} = q_{j \to i}^{(k')}$ for the conjugate move $C_{k'} = C_k^\dagger$ and $e^{-\beta E_i} f_{ij} = e^{-\beta E_j} f_{ji}$, the ideal quantum Metropolis channel satisfies $\mathcal{M}_\beta(\sigma_\beta) = \sigma_\beta$.

## Depends on

- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)
- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)
- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Detailed balance implies stationarity](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md)

## Sources

- K. Temme, T. J. Osborne, K. G. Vollbrecht, D. Poulin, and F. Verstraete, *Quantum Metropolis sampling*, Nature 471 (2011), 87–90, [DOI:10.1038/nature09770](https://doi.org/10.1038/nature09770).
- M.-H. Yung and A. Aspuru-Guzik, *A quantum–quantum Metropolis algorithm*, Proceedings of the National Academy of Sciences 109(3) (2012), 754–759, [DOI:10.1073/pnas.1111758109](https://doi.org/10.1073/pnas.1111758109).
