/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.MarginalUtilityPrices
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for marginal utility-based prices and risk-tolerance wealth processes

A constant price on a one-point space, with the integral of constant integrands as the supplied
stochastic integral, is a semimartingale market, so the laws asked of the integral can hold
together. The logarithm is a utility function with relative risk aversion `1`. The extended
utility is `-∞` at negative wealth, and second-order stochastic dominance holds between pointwise
ordered random variables.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Matrix

namespace Domains.Economics.Finance.MarginalUtilityPrices

/-- Only constant integrands are integrable. -/
private def constIntegrable (n : ℕ) (H _Z : ℝ≥0 → Unit → Fin n → ℝ) : Prop :=
  ∃ c, H = fun _ _ ↦ c

/-- A constant integrand `c` integrates to `⟨c, Z_t - Z_0⟩`. -/
private noncomputable def constStochInt (n : ℕ) (H Z : ℝ≥0 → Unit → Fin n → ℝ) :
    ℝ≥0 → Unit → ℝ :=
  open Classical in
  fun t ω ↦ if h : ∃ c, H = fun _ _ ↦ c then h.choose ⬝ᵥ (Z t ω - Z 0 ω) else 0

private theorem constStochInt_const (n : ℕ) (c : Fin n → ℝ) (Z : ℝ≥0 → Unit → Fin n → ℝ)
    (t : ℝ≥0) (ω : Unit) :
    constStochInt n (fun _ _ ↦ c) Z t ω = c ⬝ᵥ (Z t ω - Z 0 ω) := by
  have h : ∃ c', (fun _ _ ↦ c : ℝ≥0 → Unit → Fin n → ℝ) = fun _ _ ↦ c' := ⟨c, rfl⟩
  have hc : c = h.choose := congrFun (congrFun h.choose_spec 0) ()
  simp only [constStochInt, h, ↓reduceDIte]
  rw [← hc]

private theorem stronglyMeasurable_unit {m : MeasurableSpace Unit} (g : Unit → ℝ) :
    StronglyMeasurable[m] g := by
  have : g = fun _ ↦ g () := funext fun u ↦ by cases u; rfl
  rw [this]
  exact stronglyMeasurable_const

/-- A constant price on a one-point space is a semimartingale market for the integral of constant
integrands. -/
example (T : ℝ≥0) (d : ℕ) :
    IsSemimartingaleMarket (Measure.dirac ())
      (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)) T
      (fun _ _ _ ↦ 0 : ℝ≥0 → Unit → Fin d → ℝ) constIntegrable constStochInt := by
  refine ⟨inferInstance, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i ↦ ?_, fun n Z c ↦ ?_,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨stronglyAdapted_const _ _, fun _ ↦ IsCadlag.const, 0, 0, fun _ ↦ rfl,
      fun _ ↦ IsCadlag.const, Locally.of_prop (martingale_const _ _ (0 : ℝ)),
      stronglyAdapted_const _ _, fun _ ↦ IsCadlag.const, fun _ ↦ rfl, fun _ ↦ ?_,
      ae_of_all _ fun _ _ ↦ by simp⟩
    rw [BoundedVariationOn, eVariationOn.constant_on (by simp)]
    exact ENNReal.zero_ne_top
  · exact ⟨⟨c, rfl⟩, ae_of_all _ fun ω t ↦ constStochInt_const n c Z t ω⟩
  · rintro n H Z ⟨c, rfl⟩
    exact stronglyMeasurable_const
  · intro n H Z _ _ t
    exact stronglyMeasurable_unit _
  · rintro n H Z ⟨c, rfl⟩
    exact ae_of_all _ fun ω ↦ by simp [constStochInt_const]
  · rintro n H Z ⟨c, rfl⟩ hZ
    exact ae_of_all _ fun ω t ↦ by
      rw [constStochInt_const, constStochInt_const, ← hZ t ω]

/-- The logarithm is a utility function. -/
example : IsUtility Real.log := by
  refine ⟨strictConcaveOn_log_Ioi, fun x hx y _ hxy ↦ Real.log_lt_log hx hxy,
    Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt hx, ?_, ?_, ⟨1 / 2, by norm_num, ?_⟩⟩
  · rw [Real.deriv_log']
    exact tendsto_inv_nhdsGT_zero
  · rw [Real.deriv_log']
    exact tendsto_inv_atTop_zero
  · have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    filter_upwards [hlog.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    rw [Real.deriv_log, mul_inv_cancel₀ hx0.ne', div_le_iff₀ (by linarith)]
    linarith

/-- The logarithm has relative risk aversion `1`, between `1 / 2` and `2`. -/
example : HasBoundedRiskAversion Real.log := by
  refine ⟨Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt hx, 1 / 2, 2, by norm_num, by norm_num,
    fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hA : -x * deriv (deriv Real.log) x / deriv Real.log x = 1 := by
    rw [Real.deriv_log', deriv_inv]
    field_simp
  rw [hA]
  norm_num

/-- The extended utility is `-∞` at negative wealth. -/
example (U : ℝ → ℝ) (z : ℝ) (hz : z < 0) : extendedWealthUtility U z = ⊥ := by
  simp [extendedWealthUtility, not_lt.mpr hz.le, hz.ne]

/-- A random variable dominates every pointwise smaller one in the second order. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g h : Ω → ℝ) (hgh : ∀ ω, h ω ≤ g ω) :
    SecondOrderDominates P g h := fun _ _ ↦
  lintegral_mono fun _ ↦ measure_mono fun _ hω ↦ le_trans hω (hgh _)

end Domains.Economics.Finance.MarginalUtilityPrices
