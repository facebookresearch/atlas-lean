# Pirandola–Laurenza–Ottaviani–Banchi: the repeaterless bound for the pure-loss channel

Pirandola, Laurenza, Ottaviani and Banchi proved that the two-way assisted quantum and secret-key capacities of the pure-loss bosonic channel with transmissivity $\eta$ equal $-\log_2(1 - \eta)$ bits per use, via teleportation stretching and the relative entropy of entanglement.

**Theorem (Pirandola–Laurenza–Ottaviani–Banchi, 2017).** Let $\mathcal{E}_\eta$ be the pure-loss bosonic channel with transmissivity $\eta \in [0, 1)$. Its two-way assisted quantum capacity $Q_2$, entanglement-distribution capacity $D_2$ and secret-key capacity $K$, defined with unlimited two-way classical communication and local operations between channel uses and without energy constraint, all equal

$$
Q_2(\mathcal{E}_\eta) = D_2(\mathcal{E}_\eta) = K(\mathcal{E}_\eta) = -\log_2(1 - \eta)
$$

bits per channel use. The upper bound comes from a general bound. For a teleportation-covariant channel $\mathcal{E}$ on a finite-dimensional system, with Choi state $\rho_{\mathcal{E}} = (\mathrm{id} \otimes \mathcal{E})(\Phi)$ for a maximally entangled $\Phi$, every adaptive LOCC-assisted key generation protocol obeys $K(\mathcal{E}) \le E_R(\rho_{\mathcal{E}})$, the relative entropy of entanglement. A bosonic channel such as $\mathcal{E}_\eta$ has no normalizable maximally entangled input. There the bound is $K(\mathcal{E}) \le E_R(\sigma_{\mathcal{E}})$, where $\sigma_{\mathcal{E}}^\mu = (\mathrm{id} \otimes \mathcal{E})(\Phi^\mu)$ is the Choi sequence for two-mode squeezed vacua $\Phi^\mu$ of mean photon number $\mu$ per mode. Its relative entropy of entanglement is $E_R(\sigma_{\mathcal{E}}) = \inf \liminf_{\mu \to \infty} D(\sigma_{\mathcal{E}}^\mu \,\|\, \sigma_s^\mu)$, with the infimum over sequences of separable states $\sigma_s^\mu$ converging in trace norm and $D$ the relative entropy.

## Expansion

Teleportation stretching rewrites any adaptive protocol over a teleportation-covariant channel as local operations applied to tensor powers of the channel's Choi state, so the secret key generated is bounded by the regularized relative entropy of entanglement of $\rho_{\mathcal{E}}^{\otimes n}$, which by subadditivity is at most $n E_R(\rho_{\mathcal{E}})$. For the pure-loss channel, $D(\sigma^\mu \,\|\, \sigma_s^\mu)$ is computed for Gaussian separable states $\sigma_s^\mu$ along the two-mode squeezed Choi sequence, and its limit is $-\log_2(1-\eta)$. Teleportation stretching itself is carried out at finite energy $\mu$, with simulation errors measured in an energy-constrained diamond norm that vanish as $\mu \to \infty$; achievability follows from the reverse coherent information, which attains the same value.

Key unstated prerequisites needed before this node is ready for formalization:

- Two-way assisted capacities and adaptive protocols over quantum channels.
- Teleportation covariance and teleportation stretching, including the continuous-variable limit.
- Relative entropy of entanglement, its subadditivity, and the reverse coherent information.

## Depends on

- [Quantum teleportation](../../quantum-foundations/quantum-teleportation.md)
- [Converse bounds for the capacities of a quantum channel](../../quantum-operations/converse-bounds-for-the-capacities-of-a-quantum-channel.md)

## Proof depends on

- [Quantum teleportation](../../quantum-foundations/quantum-teleportation.md)
- [Converse bounds for the capacities of a quantum channel](../../quantum-operations/converse-bounds-for-the-capacities-of-a-quantum-channel.md)

## Sources

- S. Pirandola, R. Laurenza, C. Ottaviani and L. Banchi, “Fundamental limits of repeaterless quantum communications”, *Nature Communications* 8(1) (2017), 15043, [doi:10.1038/ncomms15043](https://doi.org/10.1038/ncomms15043) (the general upper bound by the relative entropy of entanglement of the Choi state or Choi sequence, the asymptotic definition of the relative entropy of entanglement for bosonic channels, and the pure-loss formula, with proofs in the Methods section).
