# Converse bound for entanglement-assisted classical capacity

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a memoryless quantum channel between nonzero finite-dimensional complex Hilbert spaces. With unlimited prior shared entanglement the classical capacity in bits per use obeys

$$
C_E(\Phi)\le
\max_{\rho}\left\{S(\rho)+S(\Phi(\rho))-
S\bigl((\Phi\otimes\mathrm{id}_R)(|\psi_\rho\rangle\langle\psi_\rho|)\bigr)\right\}.
$$

Here $\rho$ ranges over the density operators on $A$, $|\psi_\rho\rangle$ is any purification on $A\otimes R$ with a finite-dimensional reference $R$, $\mathrm{id}_R$ is the identity channel, and $S$ is von Neumann entropy in bits. The bound allows message-dependent encoding channels, not just unitary encodings.

## Depends on

- [Operational entanglement-assisted classical and quantum capacities](operational-entanglement-assisted-capacities.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Quantum mutual information](../classical-quantum-information/quantum-mutual-information.md)
- [Channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)
- [Unitary evolution and elementary gates](../../quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Fano's method for multiple hypothesis testing](../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-multiple-testing-lower-bound.md): the mutual information bound in bits for a uniform $m$-bit message ($m\ge 1$) and arbitrary conditional laws of the decoded string, including zero probabilities.
- [Entropy is at most the logarithm of the alphabet size](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Holevo's theorem](../holevo-s-theorem.md)
- [Data processing for Holevo information](../classical-quantum-information/holevo-information-data-processing.md)
- [No-signalling for local operations](../../quantum-foundations/no-signalling-for-local-operations.md)
- [Basic properties of von Neumann entropy](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Concavity of input entropy minus entropy exchange](input-entropy-minus-entropy-exchange.md)
- [Additivity and concavity of channel mutual information](additivity-of-entanglement-assisted-mutual-information.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Finite Kraus representation for complex matrix maps](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/choi-theorem/exists-kraus.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §II.C, (45)–(50), and §II.D, Lemma 2 (discarding an auxiliary input), Lemma 3 and (64).
