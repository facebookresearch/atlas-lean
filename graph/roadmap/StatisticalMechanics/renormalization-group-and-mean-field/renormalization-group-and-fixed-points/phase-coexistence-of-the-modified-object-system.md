# Phase coexistence of the modified object system at the alternating configuration

Let $\beta_c(2)$ be [the critical inverse temperature of the ordinary zero-field ferromagnetic Ising model on $\mathbb{Z}^2$](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md), and let $J > 0$ be such that $J' = \tfrac12\log\cosh 2J > \beta_c(2)$, where $J'$ is [the decimated coupling of the modified object system for the alternating image-spin configuration $\omega^{\mathrm{alt}}$](alternating-configuration-decouples-into-decorated-ising.md).

**Claim (Step 1, continued).** For such $J$, the modified object system for $\omega^{\mathrm{alt}}$ — the decorated-lattice Ising model on the internal spins $\mathbb{Z}^2_{\mathrm{int}}$ — has (at least) two distinct Gibbs measures, a "$+$" phase and a "$-$" phase. These are obtained from the two phases of the *ordinary* $\mathbb{Z}^2$ Ising model at coupling $J'$ (the usual low-temperature phase coexistence, limits of finite-volume Gibbs measures with all-"$+$" and all-"$-$" boundary conditions) transported back through the decimation identification of the two systems: each ordinary-lattice Gibbs measure determines a Gibbs measure of the decorated-lattice system by reintroducing the degree-two internal spins with their (conditionally independent, given their two neighbors) decimated-out distribution.

This page asserts nothing about the decorated-lattice internal spins' own magnetization or about essential discontinuity of the original renormalized measure's conditional probabilities, which require the further uniform bounds of a separate page.

## Depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decorated-lattice modified object system and its identification with the ordinary $\mathbb{Z}^2$ Ising model at coupling $J'$
- [Critical inverse temperature from spontaneous magnetization](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md): the critical inverse temperature $\beta_c(2)$ this page's hypothesis is phrased with
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): existence of a nonzero critical coupling for the ordinary $\mathbb{Z}^2$ Ising model

## Proof depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decimation identifying the modified object system with the ordinary $\mathbb{Z}^2$ model at coupling $J'$
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): the phase transition of the ordinary $\mathbb{Z}^2$ Ising model at $J' > \beta_c(2)$
- [The plus state is a Gibbs (DLR) state](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/plus-state-is-dlr.md): that the "+" (and, by the spin-flip symmetry of zero field, "−") phase is actually a Gibbs measure, not merely a measure with positive magnetization

## Remarks

The source's claims beyond the statement above:

- "...we need $J > \tfrac12 \cosh^{-1}(1+\sqrt2) \approx 0.76$, i.e. about $1.73\,J_c$" (Section 4.1.2, Step 1, final paragraph, p. 94), i.e. $J' = \tfrac12\log\cosh 2J > J_c = \tfrac12\log(1+\sqrt2) \approx 0.440686$, the Onsager critical coupling of $\mathbb{Z}^2$ — this page states the same hypothesis via the generic critical inverse temperature $\beta_c(2)$ instead, since $\beta_c(2)$'s explicit value is not stated on the linked page, which only gives its existence and positivity.

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167. Section, theorem and page numbers below are the preprint's, arXiv:hep-lat/9210032v1, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183). Section 4.1.2, Step 1, final paragraph (p. 94, the coupling threshold and the two phases, quoted in the Remark above).
