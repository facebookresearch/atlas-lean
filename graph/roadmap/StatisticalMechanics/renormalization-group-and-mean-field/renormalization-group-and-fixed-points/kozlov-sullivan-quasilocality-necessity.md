# Quasilocality is necessary for a nonnull Gibbs measure (Kozlov–Sullivan)

Let $\Omega = \Omega_0^{\mathbb{Z}^d}$ for a compact metric single-site space $\Omega_0$, and let $\mu$ be a Gibbs measure for a uniformly absolutely summable interaction $\Phi$ (one whose specification $\gamma = \{\gamma_\Lambda\}_{\Lambda \Subset \mathbb{Z}^d}$ is the usual DLR specification built from $\Phi$). Suppose $\mu$ is *nonnull*: for every finite $\Lambda$ and every $\sigma_\Lambda$, the single-site (equivalently, finite-volume) conditional probabilities of $\mu$ are bounded away from $0$, uniformly over the conditioning outside configuration.

**Theorem (Sullivan 1973; Kozlov 1974).** Under these hypotheses, $\mu$ is *quasilocal*: for one of its versions, the finite-volume conditional probabilities $\mu(\sigma_\Lambda \mid \omega_{\Lambda^c})$ are continuous functions of $\omega_{\Lambda^c}$ in the product topology on $\Omega$, for every finite $\Lambda$ and every $\sigma_\Lambda$.

Equivalently (the contrapositive used to prove non-Gibbsianness): if some version of $\mu$'s finite-volume conditional probabilities is essentially discontinuous at some configuration — there is no modification on a $\mu$-null set that restores continuity there — and $\mu$ is nonnull, then $\mu$ is not a Gibbs measure for any uniformly absolutely summable interaction.

This is one half of the characterization of Gibbs measures as the nonnull quasilocal measures; the converse direction (quasilocality and nonnullness imply the existence of such an interaction) is not needed here and is not stated on this page.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof; this page cites the theorem rather than stating a formalization task to prove it from first principles.

## Sources

- O. K. Kozlov, "A Gibbs description of a system of random variables", *Problemy Peredači Informacii* 10(3):94–103, 1974.
- W. G. Sullivan, "Potentials for almost Markovian random fields", *Communications in Mathematical Physics* 33:61–74, 1973.
- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 2 (statement and use of the Kozlov–Sullivan theorem as the standard route to proving non-Gibbsianness), [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183).
- A. C. D. van Enter, "Gibbsian and non-Gibbsian states at Eurandom", *Markov Processes and Related Fields* 14 (2008), <https://arxiv.org/abs/0804.4060>, Section 2 (statement of the Kozlov–Sullivan characterization in terms of quasilocality and nonnullness).
