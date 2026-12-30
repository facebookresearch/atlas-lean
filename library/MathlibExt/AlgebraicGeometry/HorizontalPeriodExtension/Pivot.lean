/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Removing a common power from holomorphic ratios

An extra factor of the variable forces each bounded function to tend to
zero. The removable singularity theorem applies, and repeated divided
differences remove common zeros until some component is nonzero.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "P₀" => nhdsWithin (0 : ℂ) {0}ᶜ

/-- At zero, continuous functions into a Hausdorff space that agree in a punctured
neighborhood have equal values by `tendsto_nhds_unique_of_eventuallyEq`. -/
theorem agree_zero {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℂ → F}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (he : Filter.EventuallyEq P₀ f g) :
    f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) he

variable {ι : Type*} {f : ι → ℂ → ℂ} {a : ι}

private theorem cancel_power (ha : ∀ᶠ t in P₀, f a t = 1) (n : ℕ)
    (g : ι → ℂ → ℂ) (dg : ∀ i, AnalyticAt ℂ (g i) 0)
    (he : ∀ᶠ t in P₀, ∀ i, g i t = t ^ n * f i t) :
    ∃ (m : ℕ) (u : ι → ℂ → ℂ), (∀ i, AnalyticAt ℂ (u i) 0) ∧
      (∃ b, u b 0 ≠ 0) ∧ ∀ᶠ t in P₀, ∀ i, u i t = t ^ m * f i t := by
  induction n generalizing g with
  | zero =>
    refine ⟨0, g, dg, ⟨a, ?_⟩, he⟩
    have h : g a 0 = 1 := by
      apply agree_zero (dg a).continuousAt (continuousAt_const (y := (1 : ℂ)))
      filter_upwards [ha, he] with t ht ht' using (ht' a).trans (by rw [ht, pow_zero, one_mul])
    exact h.trans_ne one_ne_zero
  | succ n ih =>
    by_cases hx : ∃ b, g b 0 ≠ 0
    · exact ⟨n + 1, g, dg, hx, he⟩
    push Not at hx
    apply ih (fun i => dslope (g i) 0) (fun i => (dg i).dslope 0)
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
    intro i
    have hn : t ≠ 0 := ht'
    rw [dslope_of_ne _ hn, slope_def_field, ht, hx, sub_zero, sub_zero, pow_succ',
      mul_assoc, mul_div_cancel_left₀ _ hn]

private theorem extend_power {m : ℕ} {g : ℂ → ℂ}
    (dg : ∀ᶠ t in P₀, DifferentiableAt ℂ g t) (hb : ∀ᶠ t in P₀, ‖t ^ m * g t‖ ≤ 1) :
    AnalyticAt ℂ (fun t => t ^ (m + 1) * g t) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [dg] with t ht using (differentiableAt_id.pow _).mul ht
  rw [continuousAt_iff_punctured_nhds, zero_pow (Nat.succ_ne_zero _), zero_mul,
    tendsto_zero_iff_norm_tendsto_zero]
  have h : Filter.Tendsto (fun t : ℂ => ‖t‖) P₀ (nhds 0) := by
    simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hb] with t ht
  rw [pow_succ', mul_assoc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ht

/-- For a family of functions holomorphic near the puncture with one
component identically one there, suppose the same power of the variable
makes all components bounded by one throughout a punctured neighborhood.
Then one component is nonzero near the puncture and the ratios to this
component have simultaneous analytic extensions at zero. -/
theorem analytic_pivot (ha : ∀ᶠ t in P₀, f a t = 1)
    (df : ∀ i, ∀ᶠ t in P₀, DifferentiableAt ℂ (f i) t) {m : ℕ}
    (hb : ∀ᶠ t in P₀, ∀ i, ‖t ^ m * f i t‖ ≤ 1) :
    ∃ (b : ι) (g : ι → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) 0) ∧
      ∀ᶠ t in P₀, f b t ≠ 0 ∧ ∀ i, g i t = f i t / f b t := by
  obtain ⟨n, u, du, ⟨b, hn⟩, he⟩ := cancel_power ha (m + 1)
    (fun i t => t ^ (m + 1) * f i t)
    (fun i => extend_power (df i) (hb.mono fun _ h => h i))
    (Filter.Eventually.of_forall fun _ _ => rfl)
  refine ⟨b, fun i => u i / u b, fun i => (du i).div (du b) hn, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin,
    ((du b).continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with t ht ht' ht''
  rw [ht] at ht''
  refine ⟨right_ne_zero_of_mul ht'', fun i => ?_⟩
  rw [Pi.div_apply, ht, ht, mul_div_mul_left _ _ (pow_ne_zero n (show t ≠ 0 from ht'))]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
