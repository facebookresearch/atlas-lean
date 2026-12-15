# Peierls phase coexistence of the decorated-lattice Ising model conditioned on the alternating configuration

Let $\mu_\beta^{\mathrm{dec}}$ be the zero-field nearest-neighbor Ising Gibbs measure on the decorated square lattice of [the conditioned decimated Ising model](alternating-configuration-decouples-into-decorated-ising.md): the conditional law of the undecimated sites of $\mathbb{Z}^2$, given the decimated spins are the alternating configuration $\eta^{\mathrm{alt}}$ on $(2\mathbb{Z})^2$, under the plus-phase measure $\mu_\beta^+$.

**Claim.** There is $\beta_1 < \infty$ such that for every $\beta > \beta_1$, the zero-field Ising model on the decorated square lattice undergoes a Peierls-type phase transition: it has two distinct extremal (translation-invariant) Gibbs measures, with positive and negative spontaneous magnetization respectively, obtained as the plus and minus boundary-condition limits.

A Peierls contour argument proves this for the standard nearest-neighbor Ising model on $\mathbb{Z}^d$, $d \ge 2$; the decorated square lattice differs from $\mathbb{Z}^2$ in its coordination structure (it has two undecimated-site types of different degree, not a single translation-invariant nearest-neighbor graph), so the Peierls bound that proves phase coexistence here is a separate, graph-adapted argument, not a direct instance of the $\mathbb{Z}^2$ bound. This page states the conclusion the renormalization-group non-Gibbsianness theorem needs; it does not derive the adapted Peierls bound.

## Depends on

- [Conditioning the decimated plus-phase Ising measure on the alternating configuration decouples into a decorated-lattice zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decorated-lattice zero-field Ising model this page states phase coexistence for

## Proof depends on

- [The Peierls argument: contour sums and the long-range-order criterion](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/README.md): the contour-sum method this page's proof adapts to the decorated lattice's coordination structure
- [Conditioning the decimated plus-phase Ising measure on the alternating configuration decouples into a decorated-lattice zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decorated-lattice Ising model and its zero-field property

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 4.1.2 (Israel's example, Step 2, phase coexistence of the conditioned internal system), [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183).
- R. B. Peierls, "On Ising's model of ferromagnetism", *Mathematical Proceedings of the Cambridge Philosophical Society* 32 (1936), 477–481, [doi:10.1017/S0305004100019174](https://doi.org/10.1017/S0305004100019174) (the contour argument this page's proof adapts).
