# Concavity of input entropy minus entropy exchange

Fix a quantum channel $\Phi:\mathcal L(A)\to\mathcal L(B)$ between nonzero finite-dimensional complex Hilbert spaces. For an input density operator $\rho$ let $|\psi_\rho\rangle$ be a purification on $A\otimes R$, where $R$ is a copy of $A$. Using von Neumann entropy $S$ in bits and the identity channel $\mathrm{id}_R$, put

$$
F_\Phi(\rho)=S(\rho)-S\bigl((\Phi\otimes\mathrm{id}_R)(|\psi_\rho\rangle\langle\psi_\rho|)\bigr).
$$

For any two input density operators $\rho_0,\rho_1$ and probabilities $p_0,p_1\ge 0$ with $p_0+p_1=1$,

$$
F_\Phi(p_0\rho_0+p_1\rho_1)\ge p_0F_\Phi(\rho_0)+p_1F_\Phi(\rho_1).
$$

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Basic properties of von Neumann entropy](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Concavity of quantum conditional entropy](../entropic-inequalities-and-recovery/concavity-of-quantum-conditional-entropy.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §II.D, Lemma 3, (56).
- A. S. Holevo, *On entanglement-assisted classical capacity*, Journal of Mathematical Physics 43 (2002). [arXiv:quant-ph/0106075v2](https://arxiv.org/pdf/quant-ph/0106075v2), §II, p. 6, conditional-entropy proof of concavity between (18) and (19).
