/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import MathlibExt.Analysis.VanDerCorputOscillatoryIntegral

/-! # Checks for the van der Corput oscillatory integral lemma -/

open WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

private lemma derivWithin_id_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    derivWithin (fun y : ℝ => y) (Set.Icc a b) x = 1 :=
  derivWithin_id' x _ (uniqueDiffOn_Icc hab x hx)

private lemma derivWithin_half_sq {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    derivWithin (fun y : ℝ => y ^ 2 / 2) (Set.Icc a b) x = x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private lemma iteratedDerivWithin_two_half_sq {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin 2 (fun y : ℝ => y ^ 2 / 2) (Set.Icc a b) x = 1 := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun y hy => derivWithin_half_sq hab hy) (derivWithin_half_sq hab hx)]
  exact derivWithin_id_Icc hab hx

-- First order, linear phase: the constant is `3` and the decay rate is `1 / lam`.
example (a b lam : ℝ) (hab : a < b) (hlam : 0 < lam) :
    ‖∫ x in a..b, Complex.exp (((lam * x : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / lam := by
  obtain ⟨c, -, hc, h⟩ := van_der_corput_oscillatory_integral 1 le_rfl
  have hd : ∀ x ∈ Set.Icc a b, derivWithin (fun y : ℝ => y) (Set.Icc a b) x = 1 :=
    fun x hx => derivWithin_id_Icc hab hx
  have h1 := (h a b hab (fun x => x) contDiff_id.contDiffOn
    (fun x hx => by rw [iteratedDerivWithin_one, hd x hx, abs_one])
    fun _ => Or.inl fun x hx y hy _ => by rw [hd x hx, hd y hy]).1 lam hlam
  have h2 : c * lam ^ (-1 / ((1 : ℕ) : ℝ)) = 3 / lam := by
    rw [hc, Nat.cast_one, div_one, Real.rpow_neg_one, div_eq_mul_inv]
    norm_num
  exact h1.trans h2.le

-- Second order: a Fresnel integral over any interval is at most `8 / √lam`, even across the
-- stationary point of the phase.
example (a b lam : ℝ) (hab : a < b) (hlam : 0 < lam) :
    ‖∫ x in a..b, Complex.exp (((lam * (x ^ 2 / 2) : ℝ) : ℂ) * Complex.I)‖ ≤ 8 / √lam := by
  obtain ⟨c, -, hc, h⟩ := van_der_corput_oscillatory_integral 2 one_le_two
  have h1 := (h a b hab (fun x => x ^ 2 / 2) (by fun_prop)
    (fun x hx => by rw [iteratedDerivWithin_two_half_sq hab hx, abs_one])
    fun h => absurd h (by norm_num)).1 lam hlam
  have h2 : c * lam ^ (-1 / ((2 : ℕ) : ℝ)) = 8 / √lam := by
    rw [hc, Nat.cast_two, neg_div, Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    norm_num
  exact h1.trans h2.le

-- With the amplitude `ψ x = x` on `[0, 1]`, the weight `‖ψ 1‖ + ∫ ‖ψ'‖` is `2`.
example (lam : ℝ) (hlam : 0 < lam) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (((lam * (x ^ 2 / 2) : ℝ) : ℂ) * Complex.I) * (x : ℂ)‖ ≤
      16 / √lam := by
  obtain ⟨c, -, hc, h⟩ := van_der_corput_oscillatory_integral 2 one_le_two
  have h1 := (h 0 1 one_pos (fun x => x ^ 2 / 2) (by fun_prop)
    (fun x hx => by rw [iteratedDerivWithin_two_half_sq one_pos hx, abs_one])
    fun h => absurd h (by norm_num)).2 (fun x => (x : ℂ))
      Complex.ofRealCLM.contDiff.contDiffOn lam hlam
  have hψ : ∫ x in (0 : ℝ)..1,
      ‖derivWithin (fun y : ℝ => (y : ℂ)) (Set.Icc 0 1) x‖ = 1 := by
    have hcongr : ∫ x in (0 : ℝ)..1, ‖derivWithin (fun y : ℝ => (y : ℂ)) (Set.Icc 0 1) x‖ =
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hd : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        simpa using (hasDerivAt_id' x).ofReal_comp
      simp only [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos x hx), norm_one]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
  have h2 : c * lam ^ (-1 / ((2 : ℕ) : ℝ)) = 8 / √lam := by
    rw [hc, Nat.cast_two, neg_div, Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    norm_num
  rw [hψ, h2, Complex.ofReal_one, norm_one] at h1
  refine h1.trans (le_of_eq ?_)
  ring

-- The constant is fixed by `k` alone: for `k = 3` it is `18`.
example : ∃ c : ℝ, c = 18 ∧ ∀ (a b : ℝ), a < b → ∀ φ : ℝ → ℝ,
    ContDiffOn ℝ 3 φ (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin 3 φ (Set.Icc a b) x|) →
    ∀ lam : ℝ, 0 < lam →
      ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤ c * lam ^ (-1 / (3 : ℝ)) := by
  obtain ⟨c, -, hc, h⟩ := van_der_corput_oscillatory_integral 3 (by norm_num)
  refine ⟨c, by rw [hc]; norm_num, fun a b hab φ hφ hφ3 lam hlam => ?_⟩
  exact_mod_cast (h a b hab φ (mod_cast hφ) hφ3 fun h => absurd h (by norm_num)).1 lam hlam
