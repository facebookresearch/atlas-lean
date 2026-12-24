/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Convolution model of pulsatile hormone secretion

In the convolution model of Johnson et al., the serum concentration of a hormone at time `t ≥ 0`
is `C(t) = ∫₀ᵗ S(z) E(t - z) dz + C(0) E(t)`, where the secretion rate `S` is a positive basal
rate plus finitely many Gaussian bursts and the elimination function `E` is one exponential
(one compartment) or a mixture of two (two compartments). The term `C(0) E(t)` accounts for the
hormone present at the first sample: it is exact for one-compartment elimination, whatever the
secretion before the first sample, and for two-compartment elimination it holds when all of
that hormone came from one instantaneous secretion event at time `0`. The secretion before the
first sample is a measure `ν` on the times `z ≤ 0`, which leaves the concentration
`∫ E(t - z) dν(z)` at time `t`.

The declarations keep the namespace of the wanted statement they implement. The construction of
`convolutionModel` does not use its positivity hypotheses `hS₀`, `hH` and `hSD`, which record the
source's parameter domains: the secretion formula is a continuous function of time for all real
values of `S₀`, `H` and `secretionSD`. The definition keeps them as the wanted statement has
them, and the unused-variables linter is off for that one declaration.

## Main definitions and results

* `WantedExt.Biology.PulsatileSecretionConvolutionWanted.convolutionModel`: the secretion rate
  and the serum concentration of the model.
* `WantedExt.Biology.PulsatileSecretionConvolutionWanted.initialTerm_exact_oneCompartment`: with
  one-compartment elimination, any secretion before the first sample leaves exactly
  `C(0) E(t)` at time `t ≥ 0`.
* `initialTerm_exact_twoCompartment_eventAtZero`, in the same namespace: with two-compartment
  elimination, one instantaneous secretion event at time `0` leaves `C(0) E(t)` at time `t ≥ 0`.

## References

* [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans, *AutoDecon,
  a deconvolution algorithm for identification and characterization of luteinizing hormone
  secretory bursts: Description and validation using synthetic data* (Methods, "A. Review of the
  deconvolution method", Eqs. 1–4 and the paragraph after them)][johnson2008autodecon].
-/

@[expose] public section

namespace WantedExt.Biology.PulsatileSecretionConvolutionWanted

open MeasureTheory
open scoped BigOperators

-- Each elimination function of the model agrees, at nonnegative times, with a continuous
-- function that equals `1` at time `0`.
private theorem exists_continuous_eq_of_elimination {E : ℝ → ℝ}
    (hE :
      (∃ HL : ℝ, 0 < HL ∧
        ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL)) ∨
      (∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
        ∀ s : ℝ, 0 ≤ s →
          E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
            f₂ * Real.exp (-Real.log 2 * s / HL₂))) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 1 ∧ ∀ s : ℝ, 0 ≤ s → E s = g s := by
  rcases hE with ⟨HL, -, hE⟩ | ⟨HL₁, HL₂, f₂, -, -, -, -, hE⟩
  · exact ⟨fun s => Real.exp (-Real.log 2 * s / HL), by fun_prop, by simp, hE⟩
  · exact ⟨fun s => (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
      f₂ * Real.exp (-Real.log 2 * s / HL₂), by fun_prop, by simp, hE⟩

set_option linter.unusedVariables false in
/-- The convolution model of pulsatile hormone secretion: construct secretion `S` and
serum concentration `C` (the first and second returned functions) for nonnegative times.
Secretion is a positive basal rate plus finitely many Gaussian bursts with positive heights
and a common positive standard deviation. `K = 0` is allowed; burst times have no ordering,
distinctness or sign restriction. Heights are peak amplitudes, without density normalization.
Elimination is either a single exponential with positive half-life or a mixture of two such
exponentials, with second-component fraction in the closed interval `[0, 1]`.

The initial concentration is `C₀`, and `C(t)` is the causal integral of `S(z) * E(t - z)` plus
`C(0) * E(t)`. The initial term accounts for hormone present at the first sample. It is exact
for one-compartment elimination; for two compartments it assumes that all initial hormone
came from one instantaneous secretion event at time zero, with component amounts
`(1 - f₂) * C₀` and `f₂ * C₀`. Interval integrability records the ordinary finite-interval
integrability of these continuous formulas. Finiteness and the stated parameter domains
are the model conditions adopted here.

Deconvolution estimates burst times, heights and elimination parameters from sampled
concentrations; no uniqueness or identifiability claim is made.

Source: M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
"AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data", Analytical
Biochemistry 381(1) (2008), 8–17, https://doi.org/10.1016/j.ab.2008.07.001.
Accepted manuscript, Methods, "A. Review of the deconvolution method", equations 1–4,
event-height description, basal-rate positivity, Gaussian approximation and initial-term
remark: https://pmc.ncbi.nlm.nih.gov/articles/PMC2557553/. -/
noncomputable def convolutionModel (K : ℕ) (S₀ secretionSD C₀ : ℝ)
    (PP H : Fin K → ℝ) (hS₀ : 0 < S₀) (hH : ∀ k, 0 < H k)
    (hSD : 0 < secretionSD) (E : ℝ → ℝ)
    (hE :
      (∃ HL : ℝ, 0 < HL ∧
        ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL)) ∨
      (∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
        ∀ s : ℝ, 0 ≤ s →
          E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
            f₂ * Real.exp (-Real.log 2 * s / HL₂))) :
    { model : (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ t : ℝ, 0 ≤ t →
        model.1 t = S₀ + ∑ k : Fin K,
          H k * Real.exp (-(1 / 2 : ℝ) * ((t - PP k) / secretionSD) ^ 2)) ∧
      model.2 0 = C₀ ∧
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun z => model.1 z * E (t - z)) volume 0 t) ∧
      (∀ t : ℝ, 0 ≤ t →
        model.2 t = (∫ z in (0 : ℝ)..t, model.1 z * E (t - z)) + model.2 0 * E t) } :=
  let S : ℝ → ℝ := fun t =>
    S₀ + ∑ k : Fin K, H k * Real.exp (-(1 / 2 : ℝ) * ((t - PP k) / secretionSD) ^ 2)
  ⟨(S, fun t => (∫ z in (0 : ℝ)..t, S z * E (t - z)) + C₀ * E t), by
    obtain ⟨g, hg, hg0, hEg⟩ := exists_continuous_eq_of_elimination hE
    have hE0 : E 0 = 1 := by rw [hEg 0 le_rfl, hg0]
    have hS : Continuous S := by fun_prop
    have h0 : (∫ z in (0 : ℝ)..0, S z * E (0 - z)) + C₀ * E 0 = C₀ := by simp [hE0]
    refine ⟨fun t _ => rfl, h0, fun t ht => ?_, fun t _ => ?_⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht]
      refine hS.continuousOn.mul
        ((hg.comp (continuous_sub_left t)).continuousOn.congr fun z hz => ?_)
      exact hEg (t - z) (by linarith [hz.2])
    · change _ = _ + ((∫ z in (0 : ℝ)..0, S z * E (0 - z)) + C₀ * E 0) * E t
      rw [h0]⟩

/-- **The initial term is exact for one-compartment elimination.** Let `E` be a one-compartment
elimination function, `E(s) = exp(-ln 2 · s / HL)` for `s ≥ 0` with half-life `HL > 0` (the
first case of `convolutionModel`), and let the secretion before the first sample be a measure
`ν` on the times `z ≤ 0` (`ν`-almost every `z` satisfies `z ≤ 0`), in concentration units, which
may contain instantaneous events `m • Measure.dirac z`. By the convolution of the model, this
secretion leaves the concentration `∫ E(t - z) dν(z)` at time `t`, and so the concentration
`C(0) = ∫ E(-z) dν(z)` at the first sample. Then at every time `t ≥ 0`,
`∫ E(t - z) dν(z) = C(0) E(t)`: the term `C(0) E(t)` of the model is exactly the hormone left
by the secretion before the first sample, whatever that secretion was. No finiteness of `ν` is
assumed; if `z ↦ E(-z)` is not `ν`-integrable, both sides are `0` by the convention for
non-integrable functions.

Source: [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
*AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data* (Methods, "A. Review
of the deconvolution method", the paragraph after Eq. 4)][johnson2008autodecon], which states
that the model is rigorously correct for one-compartment elimination; the proof is derived
here. -/
theorem initialTerm_exact_oneCompartment {E : ℝ → ℝ}
    (hE : ∃ HL : ℝ, 0 < HL ∧ ∀ s : ℝ, 0 ≤ s → E s = Real.exp (-Real.log 2 * s / HL))
    (ν : Measure ℝ) (hν : ∀ᵐ z ∂ν, z ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, E (t - z) ∂ν = (∫ z, E (-z) ∂ν) * E t := by
  obtain ⟨HL, -, hE⟩ := hE
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hν] with z hz
  rw [hE (t - z) (by linarith), hE (-z) (by linarith), hE t ht, ← Real.exp_add]
  congr 1
  ring

/-- **With two-compartment elimination, the initial term holds for one instantaneous secretion
event at time zero.** Let `E` be a two-compartment elimination function,
`E(s) = (1 - f₂) exp(-ln 2 · s / HL₁) + f₂ exp(-ln 2 · s / HL₂)` for `s ≥ 0` with half-lives
`HL₁, HL₂ > 0` and second-component fraction `f₂ ∈ [0, 1]` (the second case of
`convolutionModel`), and let all of the secretion before the first sample be one instantaneous
event at time `0`: a measure `ν` with `ν`-almost every `z` equal to `0` (so
`ν = ν({0}) • Measure.dirac 0`), in concentration units. Then at every time `t ≥ 0` the
concentration that this event leaves, `∫ E(t - z) dν(z)`, is `C(0) E(t)`, where
`C(0) = ∫ E(-z) dν(z)` is the concentration at the first sample: the term `C(0) E(t)` of the
model is the hormone left by this event. The hypothesis `_ht` records the page's domain of
times; the identity does not need it, since `E(t - z) = E(t)` and `E(-z) = E(0) = 1` for
`ν`-almost every `z` at every time `t`.

Source: [M. L. Johnson, L. Pipes, P. P. Veldhuis, L. S. Farhy, D. G. Boyd and W. S. Evans,
*AutoDecon, a deconvolution algorithm for identification and characterization of luteinizing
hormone secretory bursts: Description and validation using synthetic data* (Methods, "A. Review
of the deconvolution method", the paragraph after Eq. 4)][johnson2008autodecon], which states
that for two-compartment elimination the model is correct under the assumption that all of the
concentration at time `t = 0` is the result of an instantaneous secretion event at that moment;
the statement here is that this assumption suffices, and the proof is derived here. -/
theorem initialTerm_exact_twoCompartment_eventAtZero {E : ℝ → ℝ}
    (hE : ∃ HL₁ HL₂ f₂ : ℝ, 0 < HL₁ ∧ 0 < HL₂ ∧ 0 ≤ f₂ ∧ f₂ ≤ 1 ∧
      ∀ s : ℝ, 0 ≤ s →
        E s = (1 - f₂) * Real.exp (-Real.log 2 * s / HL₁) +
          f₂ * Real.exp (-Real.log 2 * s / HL₂))
    (ν : Measure ℝ) (hν : ∀ᵐ z ∂ν, z = 0) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ z, E (t - z) ∂ν = (∫ z, E (-z) ∂ν) * E t := by
  obtain ⟨HL₁, HL₂, f₂, -, -, -, -, hE⟩ := hE
  have hE0 : E 0 = 1 := by
    rw [hE 0 le_rfl]
    simp
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hν] with z hz
  simp [hz, hE0]

end WantedExt.Biology.PulsatileSecretionConvolutionWanted
