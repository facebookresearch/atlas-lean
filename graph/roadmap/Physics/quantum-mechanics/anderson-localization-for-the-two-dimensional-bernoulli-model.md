# Anderson localization throughout the spectrum for the two-dimensional Anderson–Bernoulli model

This node records a research direction: for the random Schrödinger operator H = −Δ + δV on ℓ²(ℤ²), with V an independent Bernoulli potential, establish localization at all energies, not only near the edge of the spectrum.

## What would settle it

Fix the Bernoulli law, the coupling δ > 0 and one localization property (spectral localization, exponential decay of eigenfunctions, or dynamical localization, which are different statements) and prove that it holds almost surely throughout the spectrum, or at all energies in a stated range of δ.

## Status

No cited source poses this question in the form above; it is a research direction motivated by the cited results. This page does not certify the status or novelty of any particular formulation. The status evidence for this direction is incomplete; check later literature before relying on it.

Ding and Smart prove that, for energies sufficiently close to the edge of the spectrum, the resolvent on a large square is likely to decay exponentially, which implies almost sure Anderson localization near the edge of the spectrum for this model.

This page records a research direction and asserts no theorem or present-status certification.

## Related models

These two pages concern a continuous uniform potential on $[-h,h]$ and the adjacency term $+A$ (the sum of the four neighbour shifts). They are not prerequisites for the Bernoulli model: their spectrum $[-4-h,4+h]$ is not the spectrum of the nonnegative operator $H$ above.

- [Almost-sure existence of the planar Anderson operator](anderson-operator-exists-ae.md)
- [Almost-sure spectrum of the planar Anderson operator](almost-sure-spectrum-of-the-planar-anderson-operator.md)

## Proof depends on

- [Near-edge resolvent bound for the planar Anderson–Bernoulli model](electronic-models-in-solids/planar-anderson-bernoulli-near-edge-resolvent-bound.md)

## Expansion

The linked resolvent estimate covers the lower spectral edge for the fair Bernoulli law at unit coupling. Its proof uses quantitative unique continuation that remains valid after conditioning on a regular set of frozen sites. Ding and Smart deduce almost-sure localization on the lower-edge interval from the resolvent estimate (§1.3, proof of Theorem 1.1). This establishes the edge case, not the all-spectrum claim: the roadmap still needs a proof covering energies outside that interval for the chosen law, coupling, and notion of localization.

## Sources

- J. Ding and C. K. Smart, "Anderson localization at the bottom of the spectrum for the two-dimensional Anderson–Bernoulli model", preprint (2018), abstract. <https://arxiv.org/abs/1809.09041>
