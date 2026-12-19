# Near-optimal Knill–Laflamme coefficients

A code is a subspace of a finite-dimensional physical [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Its orthogonal projector is $P = V V^{*}$, where $V$ is the encoding isometry from a logical Hilbert space into $H$. Its encoding channel is $\mathcal{E}(\tau) = V \tau V^{*}$. The noise is a [channel](../../quantum-operations/quantum-channel.md) $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ on [states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) of $H$, with finitely many Kraus operators $E_i$ (a [finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)), where $E_i^{*}$ is the adjoint of $E_i$. The vectors $|i\rangle$ form an orthonormal basis of an environment space indexed by the Kraus indices. $\operatorname{Tr}$ is the trace, $\mathrm{id}$ is the identity channel and $I$ is the identity operator on $H$.

For states $\rho, \sigma$ let $f(\rho, \sigma)$ be their [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md). Let $\mathcal{N}, \mathcal{M}$ be channels with the same input space, let $\rho$ be a state on it, and let $|\psi\rangle$ be a purification of $\rho$, that is, a unit vector in the tensor product of the input space with a copy of itself whose partial trace over the copy is $\rho$. The entanglement fidelity is $F_\rho(\mathcal{N}, \mathcal{M}) = f((\mathcal{N} \otimes \mathrm{id})(|\psi\rangle\langle\psi|), (\mathcal{M} \otimes \mathrm{id})(|\psi\rangle\langle\psi|))$. The Bures distance is $d(\mathcal{N}, \mathcal{M}) = \max_\rho \sqrt{1 - F_\rho(\mathcal{N}, \mathcal{M})}$. A code is *$\varepsilon$-correctable* under $\mathcal{N}$ if some recovery channel $\mathcal{R}$ has $d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id}) \le \varepsilon$. The optimal value is the least such $\varepsilon$, namely $\varepsilon_0 = \min_{\mathcal{R}} d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id})$.

By the [approximate Knill–Laflamme conditions](approximate-knill-laflamme-conditions.md), a choice of entries $\lambda_{ij}$ of a density operator gives a value of $\varepsilon$ as follows. Take bounded linear operators $B_{ij}$ on $H$ with $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$, that is, $P B_{ij} P = P E_i^{*} E_j P - \lambda_{ij} P$. Set $\Lambda(\rho) = \sum_{ij} \lambda_{ij} \operatorname{Tr}(\rho) |j\rangle\langle i|$ and $(\Lambda + \mathcal{B})(\rho) = \Lambda(\rho) + \sum_{ij} \operatorname{Tr}(\rho B_{ij}) |j\rangle\langle i|$, both regarded as channels on code states $\rho = P \rho P$. The value is $d(\Lambda + \mathcal{B}, \Lambda)$.

Let $\sigma$ be any state supported on the code, meaning $\sigma = P \sigma P$, or equivalently $\sigma = V \tau V^{*}$ for the encoding isometry $V$ and a logical state $\tau$. Choosing $\lambda_{ij} = \operatorname{Tr}(\sigma E_i^{*} E_j)$ gives a value of $\varepsilon$ at most twice the optimal one: $d(\Lambda + \mathcal{B}, \Lambda) \le 2 \varepsilon_0$.

## Depends on

- [Approximate Knill–Laflamme conditions](approximate-knill-laflamme-conditions.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)

## Expansion

- Define channels complementary to a channel (Bény and Oreshkov, the paragraph before equation (1)).
- Prove that channels $\mathcal{N}, \mathcal{M}$ with the same input space and complementary channels $\widehat{\mathcal{N}}, \widehat{\mathcal{M}}$ satisfying $\widehat{\mathcal{M}}^2 = \widehat{\mathcal{M}}$ obey $\frac{1}{2}d(\widehat{\mathcal{N}}, \widehat{\mathcal{N}}\widehat{\mathcal{M}}) \le \min_{\mathcal{R}} d(\mathcal{R}\mathcal{N}, \mathcal{M}) \le d(\widehat{\mathcal{N}}, \widehat{\mathcal{N}}\widehat{\mathcal{M}})$, where the minimum ranges over channels with the appropriate source and target spaces (Bény and Oreshkov, Corollary 3).
- Prove that $\widehat{\mathcal{M}}(\omega) = \tau \operatorname{Tr}(\omega)$ satisfies $\widehat{\mathcal{M}}^2 = \widehat{\mathcal{M}}$ for every logical state $\tau$ (stated without proof in Bény and Oreshkov, Example section).
- Prove that for every logical state $\tau$, $\frac{1}{2} d(\widehat{\mathcal{N}}\mathcal{E}, \Phi_\tau) \le \min_{\mathcal{R}} d(\mathcal{R}\mathcal{N}\mathcal{E}, \mathrm{id}) \le d(\widehat{\mathcal{N}}\mathcal{E}, \Phi_\tau)$, where $\widehat{\mathcal{N}}(\rho) = \sum_{ij} \operatorname{Tr}(E_i \rho E_j^{*}) |i\rangle\langle j|$ and $\Phi_\tau(\omega) = \operatorname{Tr}(\omega)\, \widehat{\mathcal{N}}\mathcal{E}(\tau)$ (stated without proof in Bény and Oreshkov, Example section).
- Prove that if $\lambda_{ij} = \operatorname{Tr}(\sigma E_i^{*} E_j)$ with $\sigma = V \tau V^{*}$, then $\Lambda(\mathcal{E}(\omega)) = \Phi_\tau(\omega)$ and $(\Lambda + \mathcal{B})(\mathcal{E}(\omega)) = \widehat{\mathcal{N}}\mathcal{E}(\omega)$ for every logical state $\omega$ (Bény and Oreshkov, proof of Corollary 2 and the paragraph after Corollary 2).

## Sources

- C. Bény and O. Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Phys. Rev. Lett. 104 (2010), 120501, arXiv:0907.5391, Corollary 3 and the paragraph after Corollary 2; the paragraph before equation (1), the proof of Corollary 2 and the Example section.
