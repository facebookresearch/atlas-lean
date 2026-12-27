# Entanglement fidelity from minimum pure-state fidelity

Let $Q$ be a nonzero finite-dimensional complex Hilbert space, $S$ a subspace of $Q$, and $\mathcal E:\mathcal L(Q)\to\mathcal L(Q)$ a quantum channel on the linear operators on $Q$. Fix a real number $\eta\ge 0$ and suppose that every unit vector $|\psi\rangle\in S$ satisfies

$$
\langle\psi|\mathcal E(|\psi\rangle\langle\psi|)|\psi\rangle\ge 1-\eta.
$$

Let $\rho$ be any density operator on $Q$ whose range lies in $S$. For any purification $|\Psi\rangle\in R\otimes Q$ of $\rho$ with a finite-dimensional reference $R$, the entanglement fidelity satisfies

$$
F_e(\rho,\mathcal E)=
\langle\Psi|(\mathrm{id}_R\otimes\mathcal E)(|\Psi\rangle\langle\Psi|)|\Psi\rangle
\ge 1-\tfrac{3}{2}\eta.
$$

Here $\mathrm{id}_R$ is the identity channel on the reference. The bound is independent of the dimensions of $S$, $Q$ and $R$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Orthogonality of finite additive characters](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/character-sums-of-linear-and-affine-forms-over-z/sum-std-add-char-dot.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Sources

- H. Barnum, E. Knill and M. A. Nielsen, *On Quantum Fidelities and Channel Capacities*, IEEE Transactions on Information Theory 46 (2000), 1317–1329. [arXiv:quant-ph/9809010v1](https://arxiv.org/pdf/quant-ph/9809010v1), §II.A–B, pp. 1–2, (9)–(10) (channel and fidelity conventions); §V.B, Theorem 2, p. 8, and (83), p. 9.
