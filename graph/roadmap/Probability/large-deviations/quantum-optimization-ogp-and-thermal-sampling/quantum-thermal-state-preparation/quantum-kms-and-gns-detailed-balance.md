# Quantum GNS and KMS detailed balance for thermal semigroups

A quantum Markov semigroup satisfies GNS or KMS detailed balance with respect to a full-rank Gibbs state $\sigma_\beta$ if its Heisenberg generator is self-adjoint for the GNS or KMS inner product weighted by $\sigma_\beta$, ensuring thermal stationarity and a real spectrum.

Let $\sigma \in \mathcal{L}(\mathcal{H})$ be a full-rank density operator ($\sigma > 0$, $\operatorname{Tr}(\sigma) = 1$, canonically the Gibbs state $\sigma_\beta = e^{-\beta H} / \operatorname{Tr}(e^{-\beta H})$), and for $s \in [0, 1]$ define the weighted inner product on $\mathcal{L}(\mathcal{H})$ by

$$
\langle A, B \rangle_{\sigma, s} := \operatorname{Tr}\bigl(\sigma^{1-s} A^\dagger \sigma^s B\bigr).
$$

The choice $s = 0$ gives the left **GNS inner product** $\langle A, B \rangle_{\mathrm{GNS}} = \operatorname{Tr}(\sigma A^\dagger B)$ (and $s = 1$ gives the right GNS inner product $\operatorname{Tr}(A^\dagger \sigma B)$, which defines an equivalent detailed-balance condition for Hermiticity-preserving superoperators), while $s = 1/2$ gives the symmetric **KMS inner product** $\langle A, B \rangle_{\mathrm{KMS}} = \operatorname{Tr}(\sigma^{1/2} A^\dagger \sigma^{1/2} B)$.

A Heisenberg-picture GKLS generator $\mathcal{L}^\dagger$ satisfies **GNS detailed balance** (respectively, **KMS detailed balance**) with respect to $\sigma$ if $\mathcal{L}^\dagger$ is self-adjoint (or, when a commuting Hamiltonian drift $i[H, \cdot]$ is present, has self-adjoint dissipator and skew-adjoint drift commuting with $\sigma$) with respect to $\langle \cdot, \cdot \rangle_{\mathrm{GNS}}$ (respectively, $\langle \cdot, \cdot \rangle_{\mathrm{KMS}}$). GNS detailed balance implies KMS detailed balance, and either implies that $\sigma$ is a stationary state ($\mathcal{L}(\sigma) = 0$) and that the dissipator has real nonpositive spectrum.

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator](gkls-lindblad-master-equation-generator.md)
- [Detailed balance implies stationarity](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator](gkls-lindblad-master-equation-generator.md)
- [Detailed balance implies stationarity](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md)

## Sources

- R. Alicki, *On the detailed balance condition for non-Hamiltonian systems*, Reports on Mathematical Physics 10(2) (1976), 249–258, [DOI:10.1016/0034-4877(76)90046-X](https://doi.org/10.1016/0034-4877(76)90046-X).
- A. Kossakowski, A. Frigerio, V. Gorini, and M. Verri, *Quantum detailed balance and KMS condition*, Communications in Mathematical Physics 57(2) (1977), 97–110, [DOI:10.1007/BF01625769](https://doi.org/10.1007/BF01625769).
