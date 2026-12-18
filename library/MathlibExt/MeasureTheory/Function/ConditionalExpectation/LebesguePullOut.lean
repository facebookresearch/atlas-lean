/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# Pull-out property of the conditional Lebesgue expectation

The conditional Lebesgue expectation `μ⁻[X | m]` of a function `X : Ω → ℝ≥0∞`
(`MeasureTheory.condLExp`) has the pull-out property: an `m`-measurable factor `g : Ω → ℝ≥0∞`
can be taken out, `μ⁻[g * X | m] =ᵐ[μ] g * μ⁻[X | m]`. Both sides take values in `ℝ≥0∞`, so no
integrability or finiteness of `g` or `X` is assumed, only a.e.-measurability of `X`. Neither
`m ≤ m0` nor σ-finiteness of `μ.trim` is assumed either: without them `μ⁻[· | m]` is `0`, so both
sides vanish, as in `MeasureTheory.condLExp_add_left` and `MeasureTheory.condLExp_smul`.

The module `Mathlib.MeasureTheory.Function.ConditionalLExpectation` lists the pull-out property
as a to-do; this file supplies it.

## Main results

* `MeasureTheory.condLExp_mul_of_measurable_left`: `μ⁻[g * X | m] =ᵐ[μ] g * μ⁻[X | m]` for an
  `m`-measurable `g : Ω → ℝ≥0∞`.
* `MeasureTheory.condLExp_indicator`: `μ⁻[s.indicator X | m] =ᵐ[μ] s.indicator (μ⁻[X | m])`
  for an `m`-measurable set `s`.

## Implementation notes

The degenerate cases (`¬ m ≤ m0`, or `μ.trim` not σ-finite) are `0 = 0`. Otherwise both sides
are `m`-measurable, so by `MeasureTheory.ae_eq_condLExp` it suffices to compare their integrals
over `m`-measurable sets. Over such a set `s`, the integral of `g * F` is the integral of `g`
against the density measure `μ.withDensity F`
(`MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul`), and this measure may be trimmed
to `m` because `g` and `s` are `m`-measurable (`MeasureTheory.setLIntegral_trim`). The trimmed
density measures of `μ⁻[X | m]` and `X` agree by `MeasureTheory.setLIntegral_condLExp`. The
indicator form is the case `g = s.indicator 1`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}

private theorem condLExp_mul_of_measurable_left_of_measurable {Ω : Type*}
    {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {g X : Ω → ℝ≥0∞} (hg : Measurable[m] g) (hX : Measurable[m0] X) :
    μ⁻[g * X | m] =ᵐ[μ] g * μ⁻[X | m] := by
  have hY : Measurable[m] (μ⁻[X | m]) := measurable_condLExp m μ X
  have hYm0 : Measurable[m0] (μ⁻[X | m]) := hY.mono hm le_rfl
  have hRHS : Measurable[m] (g * μ⁻[X | m]) := hg.mul hY
  symm
  apply ae_eq_condLExp hm _ _ hRHS
  intro s hs
  simp only [Pi.mul_apply]
  have htrim : (μ.withDensity (μ⁻[X | m])).trim hm = (μ.withDensity X).trim hm := by
    refine @Measure.ext Ω m _ _ fun t ht => ?_
    rw [trim_measurableSet_eq hm ht, trim_measurableSet_eq hm ht, withDensity_apply _ (hm t ht),
      withDensity_apply _ (hm t ht)]
    exact setLIntegral_condLExp hm μ X ht
  have hdens : ∀ F : Ω → ℝ≥0∞, Measurable[m0] F →
      ∫⁻ ω in s, g ω * F ω ∂μ = ∫⁻ ω in s, g ω ∂((μ.withDensity F).trim hm) := fun F hF => by
    rw [setLIntegral_trim hm hg hs,
      setLIntegral_withDensity_eq_setLIntegral_mul μ hF (hg.mono hm le_rfl) (hm s hs)]
    simp only [Pi.mul_apply, mul_comm (F _) (g _)]
  rw [hdens _ hYm0, hdens _ hX, htrim]

/-- **Pull-out property of the conditional Lebesgue expectation.** An `m`-measurable factor
`g : Ω → ℝ≥0∞` can be taken out of `μ⁻[· | m]`: `μ⁻[g * X | m] =ᵐ[μ] g * μ⁻[X | m]` for every
a.e.-measurable `X : Ω → ℝ≥0∞`. No integrability or finiteness of `g` or `X` is assumed, and
neither is `m ≤ m0` nor σ-finiteness of `μ.trim`: without them both sides are `0`. -/
theorem condLExp_mul_of_measurable_left {g X : Ω → ℝ≥0∞} (hg : Measurable[m] g)
    (hX : AEMeasurable[m0] X μ) :
    μ⁻[g * X | m] =ᵐ[μ] g * μ⁻[X | m] := by
  by_cases hm : m ≤ m0
  swap; · simp [condLExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap; · simp [condLExp_of_not_sigmaFinite hm hσ]
  have hXm : Measurable[m0] (hX.mk X) := hX.measurable_mk
  have hXX : X =ᵐ[μ] hX.mk X := hX.ae_eq_mk
  have hgX : g * X =ᵐ[μ] g * hX.mk X := by
    filter_upwards [hXX] with ω hω
    simp only [Pi.mul_apply, hω]
  have hcond : μ⁻[g * X | m] =ᵐ[μ] μ⁻[g * hX.mk X | m] := condLExp_congr_ae hgX
  have hmain : μ⁻[g * hX.mk X | m] =ᵐ[μ] g * μ⁻[hX.mk X | m] :=
    condLExp_mul_of_measurable_left_of_measurable hm hg hXm
  have hYeq : μ⁻[X | m] =ᵐ[μ] μ⁻[hX.mk X | m] := condLExp_congr_ae hXX
  have h3 : g * μ⁻[hX.mk X | m] =ᵐ[μ] g * μ⁻[X | m] := by
    filter_upwards [hYeq.symm] with ω hω
    simp only [Pi.mul_apply, hω]
  exact hcond.trans (hmain.trans h3)

/-- **Conditional Lebesgue expectation of an indicator.** For an `m`-measurable set `s` and an
a.e.-measurable `X : Ω → ℝ≥0∞`, `μ⁻[s.indicator X | m] =ᵐ[μ] s.indicator (μ⁻[X | m])`. As in
`condLExp_mul_of_measurable_left`, neither `m ≤ m0` nor σ-finiteness of `μ.trim` is assumed. -/
theorem condLExp_indicator {s : Set Ω} (hs : MeasurableSet[m] s) {X : Ω → ℝ≥0∞}
    (hX : AEMeasurable[m0] X μ) :
    μ⁻[s.indicator X | m] =ᵐ[μ] s.indicator (μ⁻[X | m]) := by
  have hg : Measurable[m] (s.indicator 1 : Ω → ℝ≥0∞) := by measurability
  have hpull : μ⁻[s.indicator 1 * X | m] =ᵐ[μ] s.indicator 1 * μ⁻[X | m] :=
    condLExp_mul_of_measurable_left hg hX
  have hL : s.indicator X = s.indicator 1 * X := by
    funext ω
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, Pi.mul_apply]
    · simp [Set.indicator_of_notMem hω, Pi.mul_apply]
  have hR : s.indicator (μ⁻[X | m]) = s.indicator 1 * μ⁻[X | m] := by
    funext ω
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω, Pi.mul_apply]
    · simp [Set.indicator_of_notMem hω, Pi.mul_apply]
  rw [hL, hR]
  exact hpull

end MeasureTheory
