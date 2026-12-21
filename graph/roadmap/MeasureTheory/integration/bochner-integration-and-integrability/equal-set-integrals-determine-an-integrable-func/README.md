# Equal set integrals determine an integrable function

Let $f,g$ be integrable functions from a measured space into a real Banach space. If their set integrals agree on every measurable set of finite measure, then $f=g$ almost everywhere.

## Idea

One integral over the whole domain could hide cancellation. Testing every finite-mass measurable part is what lets the integrals distinguish functions up to null sets.

## Statements

- [Agreement almost everywhere from finite-mass tests](agreement-almost-everywhere-from-finite-mass-tes.md) — `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`.
- [Uniqueness of densities over a σ-finite measure](with-density-eq-iff-of-sigma-finite.md) — `MeasureTheory.withDensity_eq_iff_of_sigmaFinite`.

## In Mathlib

- [`MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AEEqOfLIntegral.lean#L117 "MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite") — the nonnegative integral test under σ-finiteness.
