/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.ContinuationRadiusTaylorRadius

/-!
# Continuation radius and Taylor convergence radius at zero: tests

Checks finite continuation radius `1` for `(1 - z)⁻¹`, infinite continuation radius `⊤` for
`exp` starting from a small disc `ball 0 (1 / 2)`, and invariance under local germ equality at
`0`.
-/

open scoped ENNReal NNReal Topology
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

namespace MathlibExtTest.Combinatorics.ContinuationRadiusTaylorRadius

/-- The function `(1 - z)⁻¹` on `ball 0 1` has continuation radius `1`. -/
private theorem geometric_continuation_radius :
    let S := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] fun z ↦ (1 - z)⁻¹}
    sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S) = 1 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball 0 1) := by
    intro z hz
    refine ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv ?_
      |>.differentiableWithinAt
    intro hzero
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1 : z = 1 := (sub_eq_zero.mp hzero).symm
    rw [hz1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hres := (Complex.continuation_radius_pos_and_eq_taylor_radius (Metric.ball 0 1)
    (fun z ↦ (1 - z)⁻¹) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hdiff).2
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun _ ↦ (1 : ℂ))
  have hq_rad : q.radius = 1 := by
    simpa [q] using
      FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ (fun _ ↦ (1 : ℂ))
        (r := 1) one_ne_zero (by simp)
  have hq_has : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - z)⁻¹) q 0 1 := by
    refine { r_le := hq_rad.symm.le, r_pos := zero_lt_one, hasSum := fun {y} hy ↦ ?_ }
    have hyn : ‖y‖ < 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
      exact hy
    rw [zero_add]
    have hgeom : HasSum (fun n : ℕ ↦ y ^ n) (1 - y)⁻¹ := hasSum_geometric_of_norm_lt_one hyn
    convert hgeom using 1
    ext n
    simp [q]
  have hp_has : HasFPowerSeriesAt (fun z : ℂ ↦ (1 - z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff fun z ↦ (1 - z)⁻¹)) 0 := by
    let p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff fun z ↦ (1 - z)⁻¹)
    refine ⟨(p.radius ⊓ 1), ?_⟩
    refine
      { r_le := min_le_left _ _
        r_pos := lt_min ((Complex.continuation_radius_pos_and_eq_taylor_radius (Metric.ball 0 1)
          (fun z ↦ (1 - z)⁻¹) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
          hdiff).1.trans_le hres.le) zero_lt_one
        hasSum := fun {y} hy ↦ ?_ }
    have hy1 : y ∈ Metric.ball (0 : ℂ) 1 := by
      have : y ∈ Metric.eball (0 : ℂ) 1 := Metric.eball_subset_eball (min_le_right _ _) hy
      rwa [← ENNReal.coe_one, Metric.eball_coe] at this
    rw [zero_add]
    have hts := Complex.hasSum_taylorSeries_on_ball hdiff hy1
    convert hts using 1
    ext n
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, taylorCoeff, sub_zero, div_eq_inv_mul,
      smul_eq_mul]
    ring
  have heq : FormalMultilinearSeries.ofScalars ℂ (taylorCoeff fun z ↦ (1 - z)⁻¹) = q :=
    hp_has.eq_formalMultilinearSeries hq_has.hasFPowerSeriesAt
  simpa [heq, hq_rad] using hres

/-- Starting only from the half-disc `ball 0 (1 / 2)`, `Complex.exp` still has infinite
continuation radius `⊤`. -/
private theorem exp_half_ball_continuation_radius :
    let S := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] Complex.exp}
    sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S) = ⊤ := by
  have hres := (Complex.continuation_radius_pos_and_eq_taylor_radius
    (Metric.ball 0 (1 / 2)) Complex.exp Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num)) Complex.differentiable_exp.differentiableOn).2
  have hderiv : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  have hcoeff : ∀ n : ℕ, taylorCoeff Complex.exp n = (n.factorial : ℂ)⁻¹ := by
    intro n
    rw [taylorCoeff, hderiv n, Complex.exp_zero, one_div]
  have hrad : (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff Complex.exp)).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ _ ?_ ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      rw [hcoeff]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    · have hnorm : ∀ n : ℕ,
          ‖taylorCoeff Complex.exp (n + 1)‖ / ‖taylorCoeff Complex.exp n‖ =
            1 / ((n : ℝ) + 1) := by
        intro n
        rw [hcoeff (n + 1), hcoeff n, norm_inv, norm_inv, Complex.norm_natCast,
          Complex.norm_natCast, Nat.factorial_succ]
        push_cast
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfn]
      simp_rw [hnorm]
      simpa [one_div, add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop (𝓝 0))
  exact hres.trans hrad

/-- Two functions agreeing on a neighbourhood of `0` have the same continuation radius. -/
private theorem continuation_radius_congr_nhds {U₁ U₂ : Set ℂ} {F₁ F₂ : ℂ → ℂ}
    (hU₁ : IsOpen U₁) (h0₁ : 0 ∈ U₁) (hF₁ : DifferentiableOn ℂ F₁ U₁)
    (hU₂ : IsOpen U₂) (h0₂ : 0 ∈ U₂) (hF₂ : DifferentiableOn ℂ F₂ U₂)
    (heq : F₁ =ᶠ[𝓝 0] F₂) :
    let S₁ := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] F₁}
    let S₂ := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] F₂}
    sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S₁) =
      sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S₂) := by
  have h1 := (Complex.continuation_radius_pos_and_eq_taylor_radius U₁ F₁ hU₁ h0₁ hF₁).2
  have h2 := (Complex.continuation_radius_pos_and_eq_taylor_radius U₂ F₂ hU₂ h0₂ hF₂).2
  have hc : taylorCoeff F₁ = taylorCoeff F₂ := by
    ext n
    simp [taylorCoeff, heq.iteratedDeriv_eq n]
  dsimp only
  rw [h1, h2, hc]

end MathlibExtTest.Combinatorics.ContinuationRadiusTaylorRadius
