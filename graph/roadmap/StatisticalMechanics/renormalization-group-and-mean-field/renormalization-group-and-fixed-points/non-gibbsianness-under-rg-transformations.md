# Non-Gibbsianness of renormalized low-temperature Ising measures

Applying standard real-space block-spin transformations such as decimation or Kadanoff majority rule to a low-temperature 2D Ising Gibbs measure can yield a renormalized measure that fails quasilocality and is therefore not a Gibbs measure for any uniformly summable potential.

Let $\mu_\beta^+$ be the plus-phase infinite-volume Gibbs measure of the zero-field nearest-neighbor Ising model on $\mathbb{Z}^2$ at inverse temperature $\beta > 0$, and let $T_{\mathrm{dec}}$ be the $b = 2$ decimation map on $\{-1, +1\}^{\mathbb{Z}^2}$ restricting configurations to the even sublattice $(2\mathbb{Z})^2$ (identifying $(2\mathbb{Z})^2 \cong \mathbb{Z}^2$). Let $\mu'_\beta = \mu_\beta^+ \circ T_{\mathrm{dec}}^{-1}$ be the renormalized image measure.

**Theorem (van Enter–Fernández–Sokal, 1993).** There exists $\beta_0 < \infty$ such that for every $\beta > \beta_0$:

1. (Essential discontinuity / failure of quasilocality.) There exists a special renormalized configuration $\eta^{\mathrm{alt}} \in \{-1, +1\}^{\mathbb{Z}^2}$ (the alternating checkerboard configuration) such that the single-site conditional probability

$$
\mu'_\beta\big(\sigma'_0 = +1 \mid \sigma'_{\Lambda \setminus \{0\}} = \eta^{\mathrm{alt}}_{\Lambda \setminus \{0\}},\; \sigma'_{\Lambda^c} = \zeta\big)
$$

is essentially discontinuous at $\eta^{\mathrm{alt}}$ as a function of the outside configuration $\zeta$: there is $\delta > 0$ such that, for every large square $\Lambda$, the conditional expectations of $\sigma'_0$ at any configuration that is alternating on $\Lambda$ and $+$ on the next layer of image spins (arbitrary beyond) and at any configuration that is alternating on $\Lambda$ and $-$ on that layer differ by at least $\delta$; these configurations form open sets of positive $\mu'_\beta$-measure, so no modification on a $\mu'_\beta$-null set makes the conditional probabilities continuous at $\eta^{\mathrm{alt}}$.

2. (Non-Gibbsianness.) Consequently, $\mu'_\beta$ is not quasilocal and therefore cannot be a DLR Gibbs measure for any uniformly absolutely summable interaction potential $\Phi$.

This theorem shows that real-space Kadanoff RG maps are not globally defined on the Banach space of uniformly summable interactions at low temperature (here for $\beta > \tfrac12\cosh^{-1}(1+\sqrt2) \approx 0.764$, about $1.73\,\beta_c$): the internal (undecimated) spins undergo a phase transition conditioned on the alternating renormalized configuration.

## Depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): Kadanoff block-spin / decimation RG transformation
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): existence of the low-temperature Ising phase transition on $\mathbb{Z}^2$
- [Quasilocality is necessary for a nonnull Gibbs measure (Kozlov–Sullivan)](kozlov-sullivan-quasilocality-necessity.md): the route from essential discontinuity to non-Gibbsianness

## Proof depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): pushforward definition of the decimated measure $\mu'_\beta$
- [Conditioning the decimated plus-phase Ising measure on the alternating configuration decouples into a decorated-lattice zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): reduction of the conditioned internal system to a zero-field Ising model
- [Peierls phase coexistence of the decorated-lattice Ising model conditioned on the alternating configuration](peierls-coexistence-of-decorated-lattice-ising-model.md): phase coexistence of the conditioned internal system producing the essential discontinuity
- [Quasilocality is necessary for a nonnull Gibbs measure (Kozlov–Sullivan)](kozlov-sullivan-quasilocality-necessity.md): essential discontinuity of a nonnull measure's conditional probabilities implies non-Gibbsianness

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 4.1.2 (Israel's example; alternating configuration (4.2), Steps 0–3, pp. 977–987) and Theorem 4.1 (p. 987, $J > \tfrac12\cosh^{-1}(1+\sqrt2)$); majority rule in $d = 2$: Section 4.3.4, Theorem 4.5, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183).
- R. B. Griffiths and P. A. Pearce, "Mathematical properties of position-space renormalization-group transformations", *Journal of Statistical Physics* 20 (1979), 499–545, [doi:10.1007/BF01012897](https://doi.org/10.1007/BF01012897).
