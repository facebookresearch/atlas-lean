# Approximate Knill–Laflamme conditions

This page asks when a quantum code can be recovered up to a small worst-case error $\varepsilon$ after noise given by Kraus operators $E_i$. It answers with conditions on the compressed products $P E_i^{*} E_j P$ that extend the exact Knill–Laflamme conditions.

A code is a subspace of a physical Hilbert space $H$. Its orthogonal projector is $P = V V^{*}$, where $V$ is the encoding isometry from a logical Hilbert space into $H$. Its encoding channel is $\mathcal{E}(\tau) = V \tau V^{*}$. The noise is a [channel](../../quantum-operations/quantum-channel.md) $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ on states of $H$, with finitely many Kraus operators $E_i$ (a [finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)), where $E_i^{*}$ is the adjoint of $E_i$. The vectors $|i\rangle$ form an orthonormal basis of an environment space indexed by the Kraus indices. $\operatorname{Tr}$ is the trace and $\mathrm{id}$ is the identity channel.

For states $\rho, \sigma$ let $f(\rho, \sigma) = \operatorname{Tr}\sqrt{\sqrt{\rho}\,\sigma\sqrt{\rho}}$ be their [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md). Let $\mathcal{N}, \mathcal{M}$ be channels with the same input space, let $\rho$ be a state on it, and let $|\psi\rangle$ be a [purification](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md) of $\rho$. The entanglement fidelity of the two channels is $F_\rho(\mathcal{N}, \mathcal{M}) = f((\mathcal{N} \otimes \mathrm{id})(|\psi\rangle\langle\psi|), (\mathcal{M} \otimes \mathrm{id})(|\psi\rangle\langle\psi|))$. The Bures distance built from it is $d(\mathcal{N}, \mathcal{M}) = \max_\rho \sqrt{1 - F_\rho(\mathcal{N}, \mathcal{M})}$. A code with encoding channel $\mathcal{E}$ is *$\varepsilon$-correctable* under the noise $\mathcal{N}$ if some recovery channel $\mathcal{R}$ has $d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id}) \le \varepsilon$.

Take complex numbers $\lambda_{ij}$ and bounded linear operators $B_{ij}$ on $H$, one of each for every pair $i, j$ of Kraus indices. Define $\Lambda(\rho) = \sum_{ij} \lambda_{ij} \operatorname{Tr}(\rho) |j\rangle\langle i|$, $\mathcal{B}(\rho) = \sum_{ij} \operatorname{Tr}(\rho B_{ij}) |j\rangle\langle i|$ and $(\Lambda + \mathcal{B})(\rho) = \Lambda(\rho) + \mathcal{B}(\rho)$. Both $\Lambda$ and $\Lambda + \mathcal{B}$ are regarded as channels on states supported on the code, so the maximum in $d(\Lambda + \mathcal{B}, \Lambda)$ ranges over code states $\rho = P \rho P$.

**Theorem.** A code with projector $P$ is $\varepsilon$-correctable under $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ if and only if $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$ for all $i, j$. Here the $\lambda_{ij} = \langle i|\lambda|j\rangle$ are the entries of some density operator $\lambda$ on the environment space, and the $B_{ij}$ are operators on $H$ with $d(\Lambda + \mathcal{B}, \Lambda) \le \varepsilon$.

Given the $\lambda_{ij}$, the equation fixes $P B_{ij} P = P E_i^{*} E_j P - \lambda_{ij} P$. On code states $\operatorname{Tr}(\rho B_{ij}) = \operatorname{Tr}(\rho P B_{ij} P)$. On code states, $\Lambda + \mathcal{B}$ is the complementary channel $\rho \mapsto \sum_{ij} \operatorname{Tr}(E_i \rho E_j^{*}) |i\rangle\langle j|$ of the noise, because $\operatorname{Tr}(E_i \rho E_j^{*}) = \operatorname{Tr}(\rho E_j^{*} E_i)$. With $|i\rangle\langle j|$ in both sums the map need not be a channel. Bény and Oreshkov apply their criterion to the noise composed with the encoding. For $\varepsilon = 0$ this reduces to the [Knill–Laflamme conditions](is-correctable-iff-knill-laflamme.md).

## Expansion

A sound expansion adds pages for complementary channels (from a Stinespring dilation) and for Bény and Oreshkov's Theorem 1. That theorem equates the optimal recovery distance $\min_{\mathcal{R}} d(\mathcal{R}\mathcal{N}, \mathcal{M})$ with the distance between the complementary channels, optimized over the environment side. It is proved with Uhlmann's theorem and a minimax theorem. The corollary stated here follows from it.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [The Knill–Laflamme conditions](is-correctable-iff-knill-laflamme.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)

## Sources

- C. Bény and O. Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Phys. Rev. Lett. 104 (2010), 120501, arXiv:0907.5391, Definition 1 and Corollary 2.
