# Bennett–Shor–Smolin–Thapliyal (BSST) entanglement-assisted capacity theorem

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a memoryless quantum channel between nonzero finite-dimensional complex Hilbert spaces. The sender and receiver may share an arbitrary finite-dimensional bipartite pure state in advance, with no limit on the amount of entanglement and no other communication channel. Let $C_E(\Phi)$ and $Q_E(\Phi)$ be their classical and quantum capacities in bits and qubits per use, respectively.

For each density operator $\rho$ on $A$, choose any purification $|\psi_\rho\rangle$ on $R\otimes A$ with a finite-dimensional reference $R$. Let $\omega_{RB}=(\mathrm{id}_R\otimes\Phi)(|\psi_\rho\rangle\langle\psi_\rho|)$, where $\mathrm{id}_R$ leaves the reference unchanged. With $S$ denoting von Neumann entropy in bits, the capacities are determined by a single use of the channel:

$$
C_E(\Phi)=2Q_E(\Phi)=
\max_{\rho}\bigl\{S(\rho)+S(\Phi(\rho))-S(\omega_{RB})\bigr\}.
$$

The expression being maximized is the mutual information between $R$ and $B$ in bits, written $I(R:B)_\omega/\ln 2$ when $I$ uses natural logarithms. For the noiseless qubit channel $\mathrm{id}_2$, $C_E(\mathrm{id}_2) = 2$ bits (superdense coding) and $Q_E(\mathrm{id}_2) = 1$ qubit.

## Depends on

- [Operational entanglement-assisted classical and quantum capacities](operational-entanglement-assisted-capacities.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Quantum mutual information](../classical-quantum-information/quantum-mutual-information.md)
- [Additivity and concavity of channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)

## Proof depends on

- [Direct bound for entanglement-assisted classical capacity](entanglement-assisted-direct-bound.md)
- [Converse bound for entanglement-assisted classical capacity](entanglement-assisted-converse-bound.md)
- [Factor of two between assisted classical and quantum capacities](entanglement-assisted-capacity-factor-of-two.md)
- [Basic properties of von Neumann entropy](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Entropy in nats and entropy in bits](../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)
- [Superdense coding](../../quantum-foundations/superdense-coding.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §I, Table 1, p. 4 (capacity ratio), pp. 6–8 (base-two entropies, mutual information, noiseless qubit and Theorem 1, (7)); §II, (9) and footnote 2 (choice of purification); §II.A, p. 13 and §II.C, p. 21 (shared pure states).
