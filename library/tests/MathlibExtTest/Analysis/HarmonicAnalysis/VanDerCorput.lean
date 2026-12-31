/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Concrete tests for the two derivative regimes and the amplitude term. -/

noncomputable section

open Set MeasureTheory
open WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

-- A negative, strictly decreasing derivative selects the antitone branch.
example (lam : ℝ) (hl : 0 < lam) :
    ‖∫ x in (1 : ℝ)..2, Complex.exp (↑(lam * -(x ^ 2)) * Complex.I)‖ ≤ 3 * lam⁻¹ := by
  obtain ⟨c, _, hc, h⟩ := van_der_corput_oscillatory_integral 1 le_rfl
  have hab : (1 : ℝ) < 2 := by norm_num
  let φ := fun x : ℝ => -(x ^ 2)
  have hφ : ContDiffOn ℝ (↑(1 : ℕ)) φ (Icc 1 2) := (contDiff_id.pow 2).neg.contDiffOn
  have hd (x : ℝ) (hx : x ∈ Icc 1 2) : derivWithin φ (Icc 1 2) x = -(2 * x) := by
    have he := (hasDerivAt_pow 2 x).neg.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab x hx)
    simpa [φ] using! he
  have hlow (x) (hx : x ∈ Icc (1 : ℝ) 2) : 1 ≤ |iteratedDerivWithin 1 φ (Icc 1 2) x| := by
    rw [iteratedDerivWithin_one, hd x hx, abs_neg]
    exact (show (1 : ℝ) ≤ 2 * x by linarith [hx.1]).trans (le_abs_self _)
  have hm : AntitoneOn (derivWithin φ (Icc 1 2)) (Icc 1 2) := by
    intro x hx y hy hxy
    rw [hd x hx, hd y hy]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hxy zero_le_two)
  have he := (h 1 2 hab φ hφ hlow (fun _ => Or.inr hm)).1 lam hl
  have hc' : c = 3 := by norm_num [hc]
  simpa only [hc', Nat.cast_one, div_one, Real.rpow_neg_one, φ] using he

-- The first derivative vanishes inside the interval, while the second is two.
example (lam : ℝ) (hl : 0 < lam) :
    ‖∫ x in (-1 : ℝ)..1, Complex.exp (↑(lam * x ^ 2) * Complex.I)‖ ≤
      8 * lam ^ ((-1 : ℝ) / 2) := by
  obtain ⟨c, _, hc, h⟩ := van_der_corput_oscillatory_integral 2 (by decide)
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hφ : ContDiff ℝ (↑(2 : ℕ)) (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  have hd : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    norm_num [deriv_pow_field]
  have hlow (x : ℝ) (hx : x ∈ Icc (-1) 1) :
      1 ≤ |iteratedDerivWithin 2 (fun y => y ^ 2) (Icc (-1) 1) x| := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hφ.contDiffAt hx,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd,
      ((hasDerivAt_id' x).const_mul 2).deriv]
    norm_num
  have he := (h (-1) 1 hab _ hφ.contDiffOn hlow (by norm_num)).1 lam hl
  have hc' : c = 8 := by norm_num [hc]
  simpa only [hc', Nat.cast_ofNat] using he

-- A genuinely complex amplitude vanishes at the right endpoint. Its entire
-- contribution to the upper bound comes from the integral of the derivative norm.
-- The phase lacks a two-sided derivative at zero. The interval derivative is one.
example (lam : ℝ) (hl : 0 < lam) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (↑(lam * |x|) * Complex.I) *
      (((x : ℂ) - 1) * Complex.I)‖ ≤ 3 * lam⁻¹ := by
  obtain ⟨c, _, hc, h⟩ := van_der_corput_oscillatory_integral 1 le_rfl
  have heq : EqOn (fun x : ℝ => |x|) (fun x => x) (Icc 0 1) :=
    fun _ hx => abs_of_nonneg hx.1
  have hφ : ContDiffOn ℝ (↑(1 : ℕ)) (fun x : ℝ => |x|) (Icc 0 1) :=
    contDiff_id.contDiffOn.congr (fun _ hx => heq hx)
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : derivWithin (fun y => |y|) (Icc 0 1) x = 1 := by
    rw [derivWithin_congr heq (heq hx)]
    exact (hasDerivAt_id' x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hlow (x) (hx : x ∈ Icc (0 : ℝ) 1) :
      1 ≤ |iteratedDerivWithin 1 (fun y => |y|) (Icc 0 1) x| := by
    rw [iteratedDerivWithin_one, hd x hx, abs_one]
  have hm : MonotoneOn (derivWithin (fun x : ℝ => |x|) (Icc 0 1)) (Icc 0 1) := by
    intro x hx y hy _
    rw [hd x hx, hd y hy]
  let ψ := fun x : ℝ => ((x : ℂ) - 1) * Complex.I
  have hψ : ContDiffOn ℝ 1 ψ (Icc 0 1) :=
    ((Complex.ofRealCLM.contDiff.sub contDiff_const).mul contDiff_const).contDiffOn
  have hi : (∫ x in (0 : ℝ)..1, ‖derivWithin ψ (Icc 0 1) x‖) = 1 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro x hx
        have hder := (((hasDerivAt_id' x).ofReal_comp.sub_const 1).mul_const Complex.I)
          |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
        simp [ψ, hder]
      _ = _ := by norm_num [intervalIntegral.integral_const]
  have he := (h 0 1 zero_lt_one _ hφ hlow (fun _ => Or.inl hm)).2 ψ hψ lam hl
  rw [hi] at he
  have hc' : c = 3 := by norm_num [hc]
  have hp : ‖ψ 1‖ = 0 := by simp [ψ]
  simpa only [hc', Nat.cast_one, div_one, Real.rpow_neg_one, hp, zero_add, mul_one] using he
