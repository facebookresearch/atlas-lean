# Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator

A norm-continuous one-parameter semigroup of completely positive trace-preserving maps on finite-dimensional operators is generated precisely by a GKLS Lindblad superoperator combining a Hermitian Hamiltonian commutator with dissipative jump terms.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space ($d = \dim \mathcal{H} \ge 1$). A **quantum Markov semigroup** in the Schrödinger picture is a norm-continuous one-parameter semigroup $(\mathcal{T}_t)_{t \ge 0}$ ($\mathcal{T}_0 = \mathrm{id}$, $\mathcal{T}_{s+t} = \mathcal{T}_s \circ \mathcal{T}_t$) of completely positive trace-preserving (CPTP) linear maps on $\mathcal{L}(\mathcal{H})$. Its generator $\mathcal{L} = \left.\frac{d}{dt}\right|_{t=0} \mathcal{T}_t$ has the **Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) form** if there exist a Hermitian Hamiltonian $H = H^\dagger \in \mathcal{L}(\mathcal{H})$ and jump operators $L_1, \dots, L_m \in \mathcal{L}(\mathcal{H})$ such that for every $\rho \in \mathcal{L}(\mathcal{H})$,

$$
\mathcal{L}(\rho) = -i [H, \rho] + \sum_{k=1}^{m} \left(L_k \rho L_k^\dagger - \frac{1}{2} \{L_k^\dagger L_k, \rho\}\right).
$$

The Heisenberg-picture dual generator $\mathcal{L}^\dagger$ defined by $\operatorname{Tr}(A \mathcal{L}(\rho)) = \operatorname{Tr}(\mathcal{L}^\dagger(A) \rho)$ takes the form $\mathcal{L}^\dagger(A) = i[H, A] + \sum_{k=1}^m \bigl(L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\}\bigr)$ and satisfies $\mathcal{L}^\dagger(I) = 0$. The GKLS theorem characterizes generators of finite-dimensional quantum Markov semigroups as precisely the superoperators of this form.

## Depends on

- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Quantum channel](../../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Sources

- V. Gorini, A. Kossakowski, and E. C. G. Sudarshan, *Completely positive dynamical semigroups of $N$-level systems*, Journal of Mathematical Physics 17(5) (1976), 821–825, Theorem 2.2, [DOI:10.1063/1.522979](https://doi.org/10.1063/1.522979).
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Communications in Mathematical Physics 48(2) (1976), 119–130, Theorem 2, [DOI:10.1007/BF01608499](https://doi.org/10.1007/BF01608499).
- M. J. Kastoryano and K. Temme, *Quantum logarithmic Sobolev inequalities and rapid mixing*, Journal of Mathematical Physics 54(5) (2013), 052202, §II.A (Eq. (23)), [DOI:10.1063/1.4804995](https://doi.org/10.1063/1.4804995), [arXiv:1207.3261](https://arxiv.org/abs/1207.3261).
