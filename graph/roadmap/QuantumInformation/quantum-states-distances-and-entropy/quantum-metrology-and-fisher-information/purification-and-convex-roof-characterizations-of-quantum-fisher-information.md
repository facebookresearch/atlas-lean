# Purification characterization of quantum Fisher information

For a unitary encoding $e^{-i\theta H}\rho e^{i\theta H}$, the quantum Fisher information equals the least pure-state quantum Fisher information over smooth purifications.

Let $\mathcal{H}$ be a positive finite-dimensional complex Hilbert space, $\rho$ a density operator and $H$ a Hermitian operator on $\mathcal{H}$, and let $\rho_\theta = e^{-i\theta H}\rho e^{i\theta H}$.

(Fujiwara 2001) The quantum Fisher information satisfies

$$
F_Q(\rho_\theta) = \inf_{|\Psi_\theta\rangle} F_Q\bigl(|\Psi_\theta\rangle\langle\Psi_\theta|\bigr),
$$

where the infimum ranges over all smooth purifications $|\Psi_\theta\rangle$ of $\rho_\theta$.

## Proof sketch

The equality follows from Uhlmann's theorem, which relates the fidelity of mixed states to their purifications, combined with the infinitesimal Bures metric relation.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Quantum Fisher information as the infinitesimal Bures metric](quantum-fisher-information-as-infinitesimal-bures-metric.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)

## Sources

- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Sections 4.2 and 6 (numbered as in arXiv:1405.4878v4). <https://doi.org/10.1088/1751-8113/47/42/424006>
