/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevAnalytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
open Polynomial

-- `T₈` aliases to `T₂` on the four Chebyshev points `cos (j π / 3)`, as `8 ≡ 2 (mod 6)`, and
-- `T₄` aliases to `T₂` by reflection, as `4 + 2 ≡ 0 (mod 6)`.
example : chebInterp (fun x ↦ (((Chebyshev.T ℝ 8).eval x : ℝ) : ℂ)) 3 = Chebyshev.T ℂ 2 := by
  exact_mod_cast chebInterp_T_of_modEq (n := 3) (k := 8) (m := 2) (by norm_num) (Or.inl rfl)

example : chebInterp (fun x ↦ (((Chebyshev.T ℝ 4).eval x : ℝ) : ℂ)) 3 = Chebyshev.T ℂ 2 := by
  exact_mod_cast chebInterp_T_of_modEq (n := 3) (k := 4) (m := 2) (by norm_num) (Or.inr rfl)

-- Off the Chebyshev points the alias differs: at `0`, `T₈ = 1` and `T₂ = -1`, so the error of
-- the cubic interpolant of `T₈` there is `2`, twice its only Chebyshev coefficient beyond
-- degree `3`.
example : ‖(((Chebyshev.T ℝ 8).eval 0 : ℝ) : ℂ) -
    (chebInterp (fun x ↦ (((Chebyshev.T ℝ 8).eval x : ℝ) : ℂ)) 3).eval ((0 : ℝ) : ℂ)‖ = 2 := by
  have h := chebInterp_T_of_modEq (n := 3) (k := 8) (m := 2) (by norm_num) (Or.inl rfl)
  simp only [Nat.cast_ofNat] at h
  rw [h, Chebyshev.T_two]
  have h8 : (Chebyshev.T ℝ 8).eval 0 = 1 := by
    rw [show (8 : ℤ) = 2 * 4 by norm_num, Chebyshev.T_eval_two_mul_zero]
    simp [Int.negOnePow_even 4 (by decide)]
  simp [h8]
  norm_num

private theorem two_mul_norm_lt_of_mem_bernsteinEllipse {ρ : ℝ} {z : ℂ}
    (hz : z ∈ bernsteinEllipse ρ) : 2 * ‖z‖ < ρ + ρ⁻¹ := by
  have h := norm_add_le (z - 1) (z + 1)
  rw [show z - 1 + (z + 1) = 2 * z by ring, norm_mul, Complex.norm_two] at h
  exact h.trans_lt hz

private theorem norm_T_two_le : ∀ z ∈ bernsteinEllipse 100, ‖(Chebyshev.T ℂ 2).eval z‖ ≤ 5003 := by
  intro z hz
  have h := two_mul_norm_lt_of_mem_bernsteinEllipse hz
  have hz0 := norm_nonneg z
  rw [Chebyshev.T_two]
  calc ‖eval z (2 * X ^ 2 - 1)‖ = ‖2 * z ^ 2 - 1‖ := by simp
    _ ≤ ‖2 * z ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 * ‖z‖ ^ 2 + 1 := by rw [norm_mul, norm_pow, Complex.norm_two, norm_one]
    _ ≤ 5003 := by norm_num at h; nlinarith

-- For `f = T₂`, entire, the linear interpolant on the points `±1` is `T₀ = 1`; the error is `0`
-- at the endpoints and `2` at `0`. With `ρ = 100` and the bound `M = 5003` on the ellipse, the
-- theorem gives `2 ≤ 4 M ρ⁻¹ / (ρ - 1) ≈ 2.02`, while `3.9` in place of `4` would give `≈ 1.97`:
-- the constant `4` cannot be lowered to `3.9`.
example :
    let f : ℂ → ℂ := fun z ↦ (Chebyshev.T ℂ 2).eval z
    let p := chebInterp (fun y : ℝ ↦ f y) 1
    ‖f (1 : ℝ) - p.eval ((1 : ℝ) : ℂ)‖ = 0 ∧ ‖f (-1 : ℝ) - p.eval ((-1 : ℝ) : ℂ)‖ = 0 ∧
      ‖f (0 : ℝ) - p.eval ((0 : ℝ) : ℂ)‖ = 2 ∧
      ‖f (0 : ℝ) - p.eval ((0 : ℝ) : ℂ)‖ ≤ 4 * 5003 * ((100 : ℝ) ^ 1)⁻¹ / (100 - 1) ∧
      ¬ ‖f (0 : ℝ) - p.eval ((0 : ℝ) : ℂ)‖ ≤ 3.9 * 5003 * ((100 : ℝ) ^ 1)⁻¹ / (100 - 1) := by
  intro f p
  have hf : (fun y : ℝ ↦ f y) = fun y : ℝ ↦ (((Chebyshev.T ℝ 2).eval y : ℝ) : ℂ) := by
    funext y
    simp [f]
  have hp : p = 1 := by
    have h := chebInterp_T_of_modEq (n := 1) (k := 2) (m := 0) zero_le_one (Or.inl rfl)
    simp only [Nat.cast_ofNat, Nat.cast_zero] at h
    simp only [p, hf, h, Chebyshev.T_zero]
  have hbound := norm_sub_chebInterp_le_of_analytic (ρ := 100) (M := 5003) (f := f)
    (by norm_num) (Chebyshev.T ℂ 2).differentiable.differentiableOn norm_T_two_le
    (n := 1) le_rfl (x := 0) (by norm_num [Set.mem_Icc])
  have h0 : ‖f (0 : ℝ) - p.eval ((0 : ℝ) : ℂ)‖ = 2 := by
    simp [f, hp, Chebyshev.T_two]
    norm_num
  refine ⟨by simp [f, hp], by simp [f, hp, Chebyshev.T_two]; norm_num, h0, hbound, ?_⟩
  rw [h0]
  norm_num
