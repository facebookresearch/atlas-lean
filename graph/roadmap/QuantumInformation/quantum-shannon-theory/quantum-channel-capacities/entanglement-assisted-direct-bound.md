# Direct bound for entanglement-assisted classical capacity

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a memoryless quantum channel between nonzero finite-dimensional complex Hilbert spaces. For each density operator $\rho$ on $A$, take any purification $|\psi_\rho\rangle$ on $A\otimes R$, with $R$ a finite-dimensional reference. Write $\mathrm{id}_R$ for the identity channel on the reference and $S$ for von Neumann entropy in bits.

With unlimited prior shared entanglement, the classical capacity in bits per use satisfies

$$
C_E(\Phi)\ge
\max_{\rho}\left\{S(\rho)+S(\Phi(\rho))-
S\bigl((\Phi\otimes\mathrm{id}_R)(|\psi_\rho\rangle\langle\psi_\rho|)\bigr)\right\}.
$$

The maximum is the channel mutual information in bits, optimized over all input density operators.

## Depends on

- [Operational entanglement-assisted classical and quantum capacities](operational-entanglement-assisted-capacities.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Quantum mutual information](../classical-quantum-information/quantum-mutual-information.md)
- [Channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)

## Proof depends on

- [Holevo information of Weyl encodings on an input subspace](weyl-encoding-on-an-input-subspace.md)
- [Holevo–Schumacher–Westmoreland classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)
- [Entropy limits for normalized frequency-typical projections](frequency-typical-entropy-limits.md)
- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §I, (8); §II, (9) and footnote 2; §II.A, (10)–(12), the restriction to a subspace on p. 11, and (14)–(18).
