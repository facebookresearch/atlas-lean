# Approximate Knill–Laflamme conditions

A code is a subspace of a finite-dimensional physical [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Its orthogonal projector is $P = V V^{*}$, where $V$ is the encoding isometry from a logical Hilbert space into $H$. Its encoding channel is $\mathcal{E}(\tau) = V \tau V^{*}$. The noise is a [channel](../../quantum-operations/quantum-channel.md) $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ on [states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) of $H$, with finitely many Kraus operators $E_i$ (a [finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)), where $E_i^{*}$ is the adjoint of $E_i$. The vectors $|i\rangle$ form an orthonormal basis of an environment space indexed by the Kraus indices. $\operatorname{Tr}$ is the trace and $\mathrm{id}$ is the identity channel.

For states $\rho, \sigma$ let $f(\rho, \sigma)$ be their [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md). Let $\mathcal{N}, \mathcal{M}$ be channels with the same input space, let $\rho$ be a state on it, and let $|\psi\rangle$ be a purification of $\rho$, that is, a unit vector in the tensor product of the input space with a copy of itself whose partial trace over the copy is $\rho$. The entanglement fidelity of the two channels is $F_\rho(\mathcal{N}, \mathcal{M}) = f((\mathcal{N} \otimes \mathrm{id})(|\psi\rangle\langle\psi|), (\mathcal{M} \otimes \mathrm{id})(|\psi\rangle\langle\psi|))$. The Bures distance built from it is $d(\mathcal{N}, \mathcal{M}) = \max_\rho \sqrt{1 - F_\rho(\mathcal{N}, \mathcal{M})}$. A code with encoding channel $\mathcal{E}$ is *$\varepsilon$-correctable* under the noise $\mathcal{N}$ if some recovery channel $\mathcal{R}$ has $d(\mathcal{R} \mathcal{N} \mathcal{E}, \mathrm{id}) \le \varepsilon$.

For complex numbers $\lambda_{ij}$ and bounded linear operators $B_{ij}$ on $H$, one of each for every pair $i, j$ of Kraus indices, let $\Lambda(\rho) = \sum_{ij} \lambda_{ij} \operatorname{Tr}(\rho) |j\rangle\langle i|$, $\mathcal{B}(\rho) = \sum_{ij} \operatorname{Tr}(\rho B_{ij}) |j\rangle\langle i|$ and $(\Lambda + \mathcal{B})(\rho) = \Lambda(\rho) + \mathcal{B}(\rho)$. Both $\Lambda$ and $\Lambda + \mathcal{B}$ are regarded as channels on states supported on the code, so the maximum in $d(\Lambda + \mathcal{B}, \Lambda)$ ranges over code states $\rho = P \rho P$.

A code with projector $P$ is $\varepsilon$-correctable under $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ if and only if there are a density operator $\lambda$ on the environment space, with entries $\lambda_{ij} = \langle i|\lambda|j\rangle$, and bounded linear operators $B_{ij}$ on $H$ such that $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$ for all $i, j$ and $d(\Lambda + \mathcal{B}, \Lambda) \le \varepsilon$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)

## Expansion

- Define channels complementary to a channel (Bény and Oreshkov, the paragraph before equation (1)).
- Prove that the channels complementary to $\mathcal{N}(\rho) = \sum_i E_i \rho E_i^{*}$ are exactly those of the form $\widehat{\mathcal{N}}(\rho) = \sum_{ij} \operatorname{Tr}(E_i \rho E_j^{*}) |i\rangle\langle j|$ for a choice of orthonormal family $|i\rangle$ in the environment (Bény and Oreshkov, equation (1) and the sentence after it).
- Prove that channels $\mathcal{N}, \mathcal{M}$ with the same input space and complementary channels $\widehat{\mathcal{N}}, \widehat{\mathcal{M}}$ satisfy $\max_{\mathcal{R}} \min_\rho F_\rho(\mathcal{R}\mathcal{N}, \mathcal{M}) = \max_{\mathcal{R}'} \min_\rho F_\rho(\widehat{\mathcal{N}}, \mathcal{R}'\widehat{\mathcal{M}})$, where the maxima range over channels with the appropriate source and target spaces (Bény and Oreshkov, Theorem 1).
- Prove that the trace, with one-dimensional target space, is a channel complementary to the identity channel (Bény and Oreshkov, Knill–Laflamme conditions section).
- Prove that $P E_i^{*} E_j P = \lambda_{ij} P + P B_{ij} P$ for all $i,j$ implies $(\Lambda + \mathcal{B})(\mathcal{E}(\tau)) = (\widehat{\mathcal{N}}\mathcal{E})(\tau)$ for every logical state $\tau$, where $\widehat{\mathcal{N}}(\rho) = \sum_{ij} \operatorname{Tr}(E_i \rho E_j^{*}) |i\rangle\langle j|$ (Bény and Oreshkov, proof of Corollary 2).

## Sources

- C. Bény and O. Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Phys. Rev. Lett. 104 (2010), 120501, arXiv:0907.5391, Definition 1 and Corollary 2; equation (1) with the paragraph before it and the sentence after it, Theorem 1, the Knill–Laflamme conditions section and the proof of Corollary 2.
