# Phase coexistence of the modified object system at the alternating configuration

Let $\beta_c(2)$ be [the critical inverse temperature of the ordinary zero-field ferromagnetic Ising model on $\mathbb{Z}^2$](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md), and let $J > 0$ be such that $J' = \tfrac12\log\cosh 2J > \beta_c(2)$, where $J'$ is [the decimated coupling of the modified object system for the alternating image-spin configuration $\omega^{\mathrm{alt}}$](alternating-configuration-decouples-into-decorated-ising.md).

**Claim (Step 1, continued).** For such $J$, the modified object system for $\omega^{\mathrm{alt}}$ has (at least) two distinct Gibbs measures, a "$+$" phase and a "$-$" phase, obtainable as the limits of finite-volume Gibbs measures with all-"$+$" and all-"$-$" boundary conditions respectively — the usual low-temperature phase coexistence of the ordinary two-dimensional Ising model, transported through the decimation reduction at coupling $J'$.

This page states only the existence of the two phases of the ordinary-lattice system at coupling $J'$; it asserts nothing about the decorated-lattice internal spins' own magnetization or about essential discontinuity of the original renormalized measure's conditional probabilities, which require the further uniform bounds of a separate page.

Remark on the explicit threshold. The source states the condition in the equivalent explicit form $J > \tfrac12\cosh^{-1}(1+\sqrt2) \approx 0.764285$ (equivalently $J' > J_c = \tfrac12\log(1+\sqrt2) \approx 0.440686$, the Onsager critical coupling of $\mathbb{Z}^2$), using its own value for $\beta_c(2)$. This page states the hypothesis via the generic critical inverse temperature $\beta_c(2)$ instead: $\beta_c(2)$'s explicit value is not stated on the linked page, which only gives its existence and positivity.

## Depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the ordinary $\mathbb{Z}^2$ Ising model at coupling $J'$ this page states phase coexistence for
- [Critical inverse temperature from spontaneous magnetization](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md): the critical inverse temperature $\beta_c(2)$ this page's hypothesis is phrased with
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): existence of a nonzero critical coupling for the ordinary $\mathbb{Z}^2$ Ising model

## Proof depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decimation identifying the modified object system with the ordinary $\mathbb{Z}^2$ model at coupling $J'$
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): the phase transition of the ordinary $\mathbb{Z}^2$ Ising model at $J' > \beta_c(2)$

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167. Page numbers below are those of the arXiv preprint arXiv:hep-lat/9210032v1, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183). Section 4.1.2, Step 1, final paragraph (p. 94, the coupling threshold $J > \tfrac12\cosh^{-1}(1+\sqrt2)$, quoted in the Remark above, and the two phases).
