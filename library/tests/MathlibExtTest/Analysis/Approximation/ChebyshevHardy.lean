/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Approximation.ChebyshevHardy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The Chebyshev Hardy inequality on the quadratic Dirichlet polynomial -/

open MeasureTheory Polynomial.Chebyshev Real

namespace MathlibExtTest.Analysis.Approximation.ChebyshevHardy

local notation "w" => fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹

/-- **Hardy-type inequality for the Chebyshev weight.** For $u(x)=1-x^2$, the weighted
mass is $3\pi/2$, strictly less than the derivative energy $2\pi$. -/
public theorem quadratic :
    let u := fun x : ℝ ↦ 1 - x ^ 2
    let m := fun x : ℝ ↦ u x ^ 2 * (1 + x ^ 2) * w x ^ 5
    let e := fun x : ℝ ↦ deriv u x ^ 2 * w x
    let L := ∫ x in (-1)..1, m x
    let R := ∫ x in (-1)..1, e x
    IntervalIntegrable m volume (-1) 1 ∧ L ≤ R ∧ L = 3 * π / 2 ∧ R = 2 * π ∧ L < R := by
  dsimp only
  let u := fun x : ℝ ↦ 1 - x ^ 2
  have hd (x : ℝ) : deriv u x = -2 * x := by
    simp [u]
  have hw : IntervalIntegrable w volume (-1) 1 := by
    simpa only [Real.sqrt_inv] using intervalIntegrable_sqrt_one_sub_sq_inv
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * w x) volume (-1) 1 :=
    hw.continuousOn_mul (by fun_prop)
  have hcoef (x : ℝ) : deriv u x ^ 2 * w x = 4 * (x ^ 2 * w x) := by rw [hd]; ring
  have he : IntervalIntegrable (fun x ↦ deriv u x ^ 2 * w x) volume (-1) 1 := by
    simpa only [hcoef] using h₂.const_mul 4
  have hu : AbsolutelyContinuousOnInterval u (-1) 1 :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).absolutelyContinuousOnInterval
  obtain ⟨hm, hle⟩ := hardy_inequality hu (by norm_num [u]) (by norm_num [u]) he
  have h₀ : (∫ x in (-1)..1, w x) = π := by
    have h := integral_eval_T_real_measureT_zero
    rw [integral_measureT] at h
    simpa [Real.sqrt_inv] using h
  have hx₂ : (∫ x in (-1)..1, x ^ 2 * w x) = π / 2 := by
    simpa [integral_measureT, Real.sqrt_inv, pow_two] using
      integral_T_real_mul_self_measureT_of_ne_zero (n := 1) one_ne_zero
  have hL : (∫ x in (-1)..1, u x ^ 2 * (1 + x ^ 2) * w x ^ 5) = 3 * π / 2 := by
    calc
      _ = ∫ x in (-1)..1, w x + x ^ 2 * w x := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        have hp : 0 < 1 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
        let s := Real.sqrt (1 - x ^ 2)
        have hs : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hp.le
        have hs₀ : 0 < s := Real.sqrt_pos.2 hp
        change (1 - x ^ 2) ^ 2 * (1 + x ^ 2) * s⁻¹ ^ 5 = s⁻¹ + x ^ 2 * s⁻¹
        rw [← hs]
        field_simp [hs₀.ne']
      _ = _ := by rw [intervalIntegral.integral_add hw h₂, h₀, hx₂]; ring
  have hR : (∫ x in (-1)..1, deriv u x ^ 2 * w x) = 2 * π := by
    simp_rw [hcoef, intervalIntegral.integral_const_mul, hx₂]
    ring
  refine ⟨hm, hle, hL, hR, ?_⟩
  change (∫ x in (-1)..1, u x ^ 2 * (1 + x ^ 2) * w x ^ 5) < ∫ x in (-1)..1, deriv u x ^ 2 * w x
  rw [hL, hR]
  linarith [Real.pi_pos]

end MathlibExtTest.Analysis.Approximation.ChebyshevHardy
