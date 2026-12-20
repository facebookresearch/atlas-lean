/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ScaleFunctionTilt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Explicit transforms for diffusion and bounded-variation scale functions -/

open MeasureTheory Set Real ProbabilityTheory

private noncomputable def twoModes (a u b v x : ℝ) : ℝ :=
  if 0 ≤ x then a * exp (u * x) + b * exp (v * x) else 0

private lemma right_modes (a u b v x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt (twoModes a u b v) (Ici x) x := by
  have h : Continuous (fun y : ℝ ↦ a * exp (u * y) + b * exp (v * y)) := by fun_prop
  exact h.continuousWithinAt.congr (fun y hy ↦ ite_eq_left (hx.trans hy)) (ite_eq_left hx)

private abbrev transform (W : ℝ → ℝ) (β z : ℝ) :=
  IntegrableOn (fun x ↦ exp (-β * x) * W x) (Ici 0) ∧
    (∫ x in Ici (0 : ℝ), exp (-β * x) * W x) = z

private lemma eval_modes (a u b v β : ℝ) (hu : u < β) (hv : v < β) :
    transform (twoModes a u b v) β (a / (β - u) + b / (β - v)) := by
  have mode (r : ℝ) (hr : r < β) : IntegrableOn (fun x : ℝ ↦ exp ((r - β) * x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (sub_neg.mpr hr) 0)
  have value (r : ℝ) (hr : r < β) : (∫ x in Ici (0 : ℝ), exp ((r - β) * x)) = (β - r)⁻¹ := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_exp_mul_Ioi (sub_neg.mpr hr)]
    rw [mul_zero, exp_zero, show r - β = -(β - r) by ring, neg_div_neg_eq, one_div]
  have eqn : EqOn (fun x ↦ exp (-β * x) * twoModes a u b v x)
      (fun x ↦ a * exp ((u - β) * x) + b * exp ((v - β) * x)) (Ici 0) := by
    intro x hx; simp only [twoModes, ite_eq_left (show 0 ≤ x from hx), sub_mul, exp_sub, neg_mul, exp_neg]
    ring
  have iu := (mode u hu).const_mul a; have iv := (mode v hv).const_mul b
  refine ⟨IntegrableOn.congr_fun (iu.add iv) eqn.symm measurableSet_Ici, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ici eqn, integral_add iu iv, integral_const_mul,
    integral_const_mul, value u hu, value v hv, div_eq_mul_inv, div_eq_mul_inv]

-- The variance-two Gaussian increment has exponent β². Compute its tilted exponent
-- directly from the normal MGF so the scale test uses the actual changed measure.
private noncomputable abbrev P := gaussianReal 0 2

private lemma normal_exp (t : ℝ) : mgf id P t = exp (t ^ 2) := by
  rw [P, mgf_id_gaussianReal]; norm_num

private lemma tilted_exponent (t : ℝ) : cgf id (P.tilted (1 * ·)) t = (t + 1) ^ 2 - 1 := by
  have num (x : ℝ) : exp (1 * x) / mgf id P 1 * exp (t * x) =
      exp ((t + 1) * x) / mgf id P 1 := by rw [add_mul, exp_add]; ring
  rw [cgf, mgf, integral_tilted]; simp only [id_eq, smul_eq_mul]
  change log (∫ x, exp (1 * x) / mgf id P 1 * exp (t * x) ∂P) = _
  simp_rw [num, integral_div]; change log (mgf id P (t + 1) / mgf id P 1) = _
  rw [normal_exp, normal_exp, ← exp_sub, log_exp]; norm_num

-- For the quadratic exponent the root for q = 1 is 1. Its tilted transform is
-- 1 / (γ(γ+2)), giving a difference of two modes, not a single exponential.
example :
    let W := twoModes (1 / 2) 1 (-1 / 2) (-1)
    (∀ β > 1, transform W β (β ^ 2 - 1)⁻¹) ∧
    (∀ U : ℝ → ℝ, (∀ x, 0 ≤ U x) → (∀ x < 0, U x = 0) →
      (∀ x, 0 ≤ x → ContinuousWithinAt U (Ici x) x) →
      (∀ β > 1, transform U β (β ^ 2 - 1)⁻¹) → U (log 2) = 3 / 4) := by
  intro W
  constructor
  · intro β hβ
    convert eval_modes (1 / 2) 1 (-1 / 2) (-1) β hβ (by linarith) using 1
    rw [show β ^ 2 - 1 = (β - 1) * (β + 1) by ring]; simp only [sub_neg_eq_add]
    field_simp [(sub_pos.mpr hβ).ne', show 0 < β + 1 by linarith]; ring
  · intro U hU₀ hneg hright hu
    let V := twoModes (1 / 2) 0 (-1 / 2) (-2)
    have hv₀ (x : ℝ) : 0 ≤ V x := by
      by_cases hx : 0 ≤ x
      · have h := exp_le_one_iff.mpr (show -2 * x ≤ 0 by linarith)
        simp only [V, twoModes, ite_eq_left hx, zero_mul, exp_zero, mul_one]; linarith
      · simp [V, twoModes, hx]
    have hv (γ : ℝ) (hγ : 0 < γ) : transform V γ ((γ + 1) ^ 2 - 1 ^ 2)⁻¹ := by
      convert eval_modes (1 / 2) 0 (-1 / 2) (-2) γ hγ (by linarith) using 1
      rw [show (γ + 1) ^ 2 - 1 ^ 2 = γ * (γ + 2) by ring]; simp only [sub_neg_eq_add, sub_zero]
      field_simp [hγ.ne', show 0 < γ + 2 by linarith]; ring
    have base (β : ℝ) : cgf id P β = β ^ 2 := by rw [cgf, normal_exp, log_exp]
    have e := scaleFunction_esscher_tilt P (c := 1) (q := 1) (by rw [base]; norm_num)
      (fun β _ ↦ integrable_exp_mul_gaussianReal _) hU₀ hv₀
      (fun x hx ↦ ⟨hneg _ hx, ite_eq_right hx.not_ge⟩)
      (fun x hx ↦ ⟨hright x hx, right_modes _ _ _ _ x hx⟩)
      (fun β hβ ↦ by rw [base]; exact hu β hβ)
      (fun γ hγ ↦ by rw [tilted_exponent]; simpa only [one_pow] using hv γ hγ) (log 2)
    have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [e]; norm_num [V, twoModes, ht, exp_log, show -(2 : ℝ) * log 2 = -(log 2 + log 2) by ring,
      exp_neg, exp_add]

-- At q = 0 the exponent β(β-1)/(β+1) has two nonnegative roots. Using the *larger*
-- root recovers the value at zero even though this scale function jumps there.
example (β : ℝ) (hβ : 1 < β) :
    transform (twoModes 2 1 (-1) 0) β (β * (β - 1) / (β + 1))⁻¹ := by
  convert eval_modes 2 1 (-1) 0 β hβ (by linarith) using 1
  rw [sub_zero]; field_simp [(sub_pos.mpr hβ).ne', show 0 < β by linarith]; ring

example (W : ℝ → ℝ) (hn : ∀ x, 0 ≤ W x) (hz : ∀ x < 0, W x = 0)
    (hr : ∀ x, 0 ≤ x → ContinuousWithinAt W (Ici x) x)
    (hw : ∀ β > 1, transform W β (β * (β - 1) / (β + 1))⁻¹) :
    W 0 = 1 ∧ W (log 2) = 3 ∧ W (-1) = 0 := by
  let ψ := fun β : ℝ ↦ β * (β - 1) / (β + 1)
  let V := twoModes 2 0 (-1) (-1)
  have hroot : ψ 1 = 0 := by norm_num [ψ]
  have hv₀ (x : ℝ) : 0 ≤ V x := by
    by_cases hx : 0 ≤ x
    · have h := exp_le_one_iff.mpr (neg_nonpos.mpr hx); simp [V, twoModes, hx]; linarith
    · simp [V, twoModes, hx]
  have hv (γ : ℝ) (hγ : 0 < γ) : transform V γ (ψ (γ + 1) - ψ 1)⁻¹ := by
    rw [hroot, sub_zero]; unfold ψ
    convert eval_modes 2 0 (-1) (-1) γ hγ (by linarith) using 1
    simp only [add_sub_cancel_right, sub_zero, sub_neg_eq_add]
    field_simp [hγ.ne', show 0 < γ + 1 by linarith, show 0 < γ + 1 + 1 by linarith]; ring
  have e := scaleFunction_eq_exp_mul_of_tilt hroot hn hv₀
    (fun x hx ↦ ⟨hz _ hx, ite_eq_right hx.not_ge⟩) (fun x hx ↦ ⟨hr _ hx, right_modes _ _ _ _ x hx⟩)
    (fun β hβ ↦ by simpa only [sub_zero] using hw β hβ) hv
  refine ⟨?_, ?_, hz _ (by norm_num)⟩
  · rw [e]; norm_num [V, twoModes]
  · rw [e]; norm_num [V, twoModes, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), exp_neg, exp_log]
