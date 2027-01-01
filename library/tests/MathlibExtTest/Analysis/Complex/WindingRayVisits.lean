/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.WindingRayVisits
import MathlibExt.Analysis.Complex.WindingNumber

open Real Complex Set Function WindingRayVisits
open scoped ContDiff

-- Two turns: no integer can give the integral and also satisfy the stated image-point bound.
example : let γ := circleMap (0 : ℂ) 1
    let b := 2 * (2 * π)
    let hits := {z : ℂ | z.re ≤ 0 ∧ z.im = 0} ∩ γ '' Icc 0 b
    γ 0 = γ b ∧ ContDiff ℝ ∞ γ ∧ (∀ t, γ t ≠ 0 ∧ deriv γ t ≠ 0) ∧ hits.Finite ∧
      ¬ ∃ k : ℤ, angularIntegral γ 0 b = (2 * π) * k ∧ |k| ≤ (hits.ncard : ℤ) := by
  dsimp only
  obtain ⟨hclose, hs, hreg, hhits, hi⟩ := repeated_circle 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hclose hhits hi
  refine ⟨hclose, hs, hreg, hhits ▸ finite_singleton _, ?_⟩
  rintro ⟨k, hk, hsize⟩
  rw [hi, mul_comm (2 : ℝ) (2 * π)] at hk
  have hnum : (2 : ℝ) = k := mul_left_cancel₀ Real.two_pi_pos.ne' hk
  have he : k = 2 := by exact_mod_cast hnum.symm
  rw [hhits, ncard_singleton, he] at hsize; norm_num at hsize

-- The angular integral makes no contribution from a varying positive radius, even with reversed
-- integration limits. A constant angle, including an interval of repeated ray visits, gives zero.
example : angularIntegral (fun t => circleMap 0 (Real.exp t) (3 * t)) 2 1 = -3 ∧
    angularIntegral (fun t => circleMap 0 (Real.exp t) π) 0 1 = 0 := by
  constructor
  · convert angularIntegral_polar (ρ := Real.exp) (θ := fun t : ℝ => 3 * t) (a := 2) (b := 1)
      Real.contDiff_exp (by fun_prop) (fun t _ => Real.exp_pos t) using 1; norm_num
  · simpa using angularIntegral_polar (ρ := Real.exp) (θ := fun _ => π) (a := 0) (b := 1)
      Real.contDiff_exp contDiff_const (fun t _ => Real.exp_pos t)

-- Clockwise traversal also gives two distinct visits to each direction in the half-open interval.
example (α : ℝ) : ∃ τ : Fin 2 → ℝ, Injective τ ∧ ∀ j, τ j ∈ Ioc 0 (2 * (2 * π)) ∧
    circleMap 0 1 (-τ j) = circleMap 0 1 α := by
  let b : ℝ := 2 * (2 * π)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp (t : ℝ) (_ : t ∈ uIcc 0 b) : 0 < (1 : ℝ) := zero_lt_one
  have hclose : circleMap 0 1 (-(0 : ℝ)) = circleMap 0 1 (-b) := by
    simpa [b] using ((periodic_circleMap 0 1).int_mul_eq (-2)).symm
  obtain ⟨k, hk, H⟩ := closed_polar_visits (ρ := fun _ => 1) (θ := fun x => -x) hb
    contDiff_const contDiff_neg hp hclose
  rw [angularIntegral_polar contDiff_const contDiff_neg hp] at hk
  have hnum : (k : ℝ) = -2 := by
    apply mul_right_cancel₀ Real.two_pi_pos.ne'; calc
      (k : ℝ) * (2 * π) = -b - -0 := hk.symm
      _ = (-2 : ℝ) * (2 * π) := by dsimp [b]; ring
  have he : k = -2 := by exact_mod_cast hnum
  subst k; exact H α

-- Integrality, unlike the bound by image points, already holds for all closed piecewise C¹
-- paths avoiding 0.
example {z : ℂ} (γ : Path z z) (hγ : γ.IsPiecewiseC1) (hz : (0 : ℂ) ∉ range γ) :
    ∃ k : ℤ, Complex.windingNumber γ 0 = k := Complex.exists_windingNumber_eq_intCast hγ hz
