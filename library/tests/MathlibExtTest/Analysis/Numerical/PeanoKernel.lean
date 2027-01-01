/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.Numerical.PeanoKernel

open Set MeasureTheory Polynomial MetaMathlibExt

namespace MathlibExtTest.Analysis.Numerical.PeanoKernel

-- The integral formula, for a function with `n + 1` continuous derivatives on the whole line.
example {a b : ℝ} (hab : a < b) {n : ℕ} {ι : Type*} [Fintype ι] (L : QuadratureFunctional a b n ι)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ n → L.eval (fun x => p.eval x) = 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) f) :
    L.eval f = ∫ t in a..b, L.peanoKernel t * iteratedDerivWithin (n + 1) f (Icc a b) t :=
  L.eval_eq_integral_peanoKernel_mul hab hL hf.contDiffOn

/-! ### The trapezoidal rule -/

/-- For `a ≤ b`, the error of the trapezoidal rule, `∫ f - (b - a) / 2 * (f a + f b)`, with
`n = 1`. -/
noncomputable def trapezoidError {a b : ℝ} (hab : a ≤ b) : QuadratureFunctional a b 1 (Fin 2) where
  node := ![a, b]
  node_mem i := by fin_cases i <;> simp [hab]
  order _ := 0
  order_le _ := zero_le_one
  coeff _ := -((b - a) / 2)
  weight _ := 1
  intervalIntegrable_weight := intervalIntegrable_const

lemma trapezoidError_eval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (trapezoidError hab).eval f = (∫ x in a..b, f x) - (b - a) / 2 * (f a + f b) := by
  simp only [QuadratureFunctional.eval, trapezoidError, Fin.sum_univ_two, iteratedDerivWithin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  ring

-- The trapezoidal rule is exact for polynomials of degree at most `1`.
lemma trapezoidError_eval_polynomial {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) (hp : p.natDegree ≤ 1) :
    (trapezoidError hab).eval (fun x => p.eval x) = 0 := by
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
  rw [trapezoidError_eval]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

-- Its Peano kernel is `-(t - a) (b - t) / 2` on `(a, b)`.
lemma trapezoidError_peanoKernel {a b t : ℝ} (ht : t ∈ Ioo a b) :
    (trapezoidError (ht.1.trans ht.2).le).peanoKernel t = -((t - a) * (b - t) / 2) := by
  have hc : Continuous (truncatedPower 1 t) := by
    have h : truncatedPower 1 t = fun x => max (x - t) 0 := by
      ext x
      rcases lt_or_ge t x with h | h
      · rw [truncatedPower_of_lt h, max_eq_left (sub_nonneg.2 h.le)]
        simp
      · rw [truncatedPower_of_le h, max_eq_right (sub_nonpos.2 h)]
    rw [h]
    fun_prop
  have hint : ∫ x in a..b, truncatedPower 1 t x = (b - t) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_truncatedPower_succ (Or.inl one_pos)) (hc.intervalIntegrable a b),
      truncatedPower_of_lt ht.2, truncatedPower_of_le ht.1.le]
    norm_num [Nat.factorial]
  simp only [QuadratureFunctional.peanoKernel, trapezoidError, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Nat.sub_zero, hint,
    truncatedPower_of_lt ht.2, truncatedPower_of_le ht.1.le]
  norm_num [Nat.factorial]
  ring

-- The kernel is the functional applied to the truncated power, at every `t`: no node carries a
-- derivative of order `1`.
example {a b : ℝ} (hab : a < b) (t : ℝ) :
    (trapezoidError hab.le).peanoKernel t =
      (∫ x in a..b, truncatedPower 1 t x) -
        (b - a) / 2 * (truncatedPower 1 t a + truncatedPower 1 t b) := by
  rw [← trapezoidError_eval hab.le]
  exact (trapezoidError hab.le).peanoKernel_eq_eval hab fun _ h => absurd h zero_ne_one

lemma integral_trapezoidError_peanoKernel {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, (trapezoidError hab.le).peanoKernel t = -((b - a) ^ 3 / 12) := by
  have h := (trapezoidError hab.le).eval_pow_succ_eq hab (trapezoidError_eval_polynomial hab.le)
  rw [trapezoidError_eval, integral_pow] at h
  norm_num [Nat.factorial] at h
  linarith

-- The error of the trapezoidal rule, as an integral.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    (∫ x in a..b, f x) - (b - a) / 2 * (f a + f b) =
      ∫ t in a..b, -((t - a) * (b - t) / 2) * iteratedDerivWithin 2 f (Icc a b) t := by
  rw [← trapezoidError_eval hab.le, (trapezoidError hab.le).eval_eq_integral_peanoKernel_mul hab
    (trapezoidError_eval_polynomial hab.le) (by norm_num; exact hf)]
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [trapezoidError_peanoKernel ht, Nat.reduceAdd]

-- The error of the trapezoidal rule, in mean value form.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x) - (b - a) / 2 * (f a + f b) =
      -((b - a) ^ 3 / 12) * iteratedDeriv 2 f ξ := by
  obtain ⟨ξ, hξ, h⟩ :=
    (trapezoidError hab.le).exists_eval_eq_iteratedDeriv_mul_integral_peanoKernel hab
      (trapezoidError_eval_polynomial hab.le)
      (Or.inr fun t ht => by
        rw [trapezoidError_peanoKernel ht]
        have h1 := sub_pos.2 ht.1
        have h2 := sub_pos.2 ht.2
        exact neg_nonpos.2 (by positivity))
      (f := f) (by norm_num; exact hf)
  refine ⟨ξ, hξ, ?_⟩
  rw [← trapezoidError_eval hab.le, h, integral_trapezoidError_peanoKernel hab, mul_comm]

/-! ### A functional with a derivative of order exactly `n` -/

/-- The functional `f 1 - f 0 - f' 0` on `[0, 1]`, with `n = 1` and no integral term, where `f' 0`
is the derivative at `0` within `[0, 1]`, that is, the right derivative where it exists. -/
noncomputable def forwardDifferenceError : QuadratureFunctional 0 1 1 (Fin 3) where
  node := ![1, 0, 0]
  node_mem i := by fin_cases i <;> simp
  order := ![0, 0, 1]
  order_le i := by fin_cases i <;> simp
  coeff := ![1, -1, -1]
  weight _ := 0
  intervalIntegrable_weight := intervalIntegrable_const

-- `f 1 - f 0 - f' 0 = ∫ (1 - t) f'' t` over `[0, 1]`, with derivatives taken within `[0, 1]`, so
-- that `f' 0` is the right derivative at `0`.
example {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    f 1 - f 0 - derivWithin f (Icc 0 1) 0 =
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedDerivWithin 2 f (Icc 0 1) t := by
  have heval (g : ℝ → ℝ) :
      forwardDifferenceError.eval g = g 1 - g 0 - derivWithin g (Icc 0 1) 0 := by
    simp [QuadratureFunctional.eval, forwardDifferenceError, Fin.sum_univ_three]
    ring
  have hL (p : ℝ[X]) (hp : p.natDegree ≤ 1) :
      forwardDifferenceError.eval (fun x => p.eval x) = 0 := by
    obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
    have hd : HasDerivWithinAt (fun x => (C c * X + C d).eval x) c (Icc 0 1) (0 : ℝ) := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).add_const d).hasDerivWithinAt
    rw [heval, hd.derivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp))]
    simp
  rw [← heval, forwardDifferenceError.eval_eq_integral_peanoKernel_mul one_pos hL
    (by norm_num; exact hf)]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp [QuadratureFunctional.peanoKernel, forwardDifferenceError, Fin.sum_univ_three,
    truncatedPower_of_lt ht.2, truncatedPower_of_le ht.1.le]

#print axioms QuadratureFunctional.peanoKernel_eq_eval

#print axioms QuadratureFunctional.eval_eq_integral_peanoKernel_mul

#print axioms QuadratureFunctional.exists_eval_eq_iteratedDeriv_mul_integral_peanoKernel

#print axioms QuadratureFunctional.eval_pow_succ_eq

end MathlibExtTest.Analysis.Numerical.PeanoKernel
