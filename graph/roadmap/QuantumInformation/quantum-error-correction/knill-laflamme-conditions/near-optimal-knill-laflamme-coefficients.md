# Near-optimal Knill–Laflamme coefficients

The approximate Knill–Laflamme conditions leave the coefficients $\lambda_{ij}$ free. This page asks how well one explicit choice does against the best possible choice. That choice reads the coefficients off a single state supported on the code.

A code is a subspace of a physical Hilbert space $H$. Its orthogonal projector is $P = V V^{*}$, where $V$ is the encoding isometry from a logical Hilbert space into $H$. Its encoding channel is $\mathcal{E}(\tau) = V \tau V^{*}$. The noise is a [channel](../../quantum-operations/quantum-channel.md) $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ on states of $H$, with finitely many Kraus operators $E_i$ (a [finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)), where $E_i^{*}$ is the adjoint of $E_i$. The vectors $|i\rangle$ form an orthonormal basis of an environment space indexed by the Kraus indices. $\operatorname{Tr}$ is the trace, $\mathrm{id}$ is the identity channel and $I$ is the identity operator on $H$.

For states $\rho, \sigma$ let $f(\rho, \sigma) = \operatorname{Tr}\sqrt{\sqrt{\rho}\,\sigma\sqrt{\rho}}$ be their [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md). Let $\mathcal{N}, \mathcal{M}$ be channels with the same input space, let $\rho$ be a state on it, and let $|\psi\rangle$ be a [purification](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md) of $\rho$. The entanglement fidelity is $F_\rho(\mathcal{N}, \mathcal{M}) = f((\mathcal{N} \otimes \mathrm{id})(|\psi\rangle\langle\psi|), (\mathcal{M} \otimes \mathrm{id})(|\psi\rangle\langle\psi|))$. The Bures distance is $d(\mathcal{N}, \mathcal{M}) = \max_\rho \sqrt{1 - F_\rho(\mathcal{N}, \mathcal{M})}$. A code is *$\varepsilon$-correctable* under $\mathcal{N}$ if some recovery channel $\mathcal{R}$ has $d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id}) \le \varepsilon$. The optimal value is the least such $\varepsilon$, namely $\varepsilon_0 = \min_{\mathcal{R}} d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id})$.

By the [approximate Knill–Laflamme conditions](approximate-knill-laflamme-conditions.md), a choice of entries $\lambda_{ij}$ of a density operator gives a value of $\varepsilon$ as follows. Take bounded linear operators $B_{ij}$ on $H$ with $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$, that is, $P B_{ij} P = P E_i^{*} E_j P - \lambda_{ij} P$. Set $\Lambda(\rho) = \sum_{ij} \lambda_{ij} \operatorname{Tr}(\rho) |j\rangle\langle i|$ and $(\Lambda + \mathcal{B})(\rho) = \Lambda(\rho) + \sum_{ij} \operatorname{Tr}(\rho B_{ij}) |j\rangle\langle i|$, both regarded as channels on code states $\rho = P \rho P$. The value is $d(\Lambda + \mathcal{B}, \Lambda)$.

**Theorem.** Let $\sigma$ be any state supported on the code, meaning $\sigma = P \sigma P$, or equivalently $\sigma = V \tau V^{*}$ for the encoding isometry $V$ and a logical state $\tau$. Choosing $\lambda_{ij} = \operatorname{Tr}(\sigma E_i^{*} E_j)$ gives a value of $\varepsilon$ at most twice the optimal one: $d(\Lambda + \mathcal{B}, \Lambda) \le 2 \varepsilon_0$.

The support condition is needed. Take the noise with Kraus operators $P$ and $I - P$, which is the identity on the code. A state $\sigma$ supported on the orthogonal complement then gives distance $1$, not $0$.

## Expansion

A sound expansion adds pages for complementary channels (from a Stinespring dilation) and for Bény and Oreshkov's Theorem 1. That theorem equates the optimal recovery distance $\min_{\mathcal{R}} d(\mathcal{R}\mathcal{N}, \mathcal{M})$ with the distance between the complementary channels, optimized over the environment side. It is proved with Uhlmann's theorem and a minimax theorem. The factor-two statement is their Corollary 3.

## Depends on

- [Approximate Knill–Laflamme conditions](approximate-knill-laflamme-conditions.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)

## Sources

- C. Bény and O. Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Phys. Rev. Lett. 104 (2010), 120501, arXiv:0907.5391, Corollary 3 and the paragraph after Corollary 2.
