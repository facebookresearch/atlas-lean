/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.FactorCancellation
public import MathlibExt.NumberTheory.SquarefreeBinomial.VaughanRanges
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short factors in Vaughan's identity

Use summation by parts for the increasing logarithmic weight on the
second factor. The cost of summing the lengths over the first factor
is a harmonic number.
-/

public section

open Finset

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma weighted {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (z : ℕ → ℂ)
    {K : ℝ} (hw : 0 ≤ w (a + 1))
    (hm : ∀ i ∈ Ico a b, w (i + 1) ≤ w (i + 1 + 1))
    (hz : ∀ i ∈ Icc a b, ‖∑ y ∈ Ioc i b, z y‖ ≤ K) :
    ‖∑ y ∈ Ioc a b, (w y : ℂ) * z y‖ ≤ w (b + 1) * K := by
  let s (i : ℕ) := ∑ y ∈ Ioc i b, z y
  let g (i : ℕ) := (w (i + 1) : ℂ) * s i
  have he : ∑ y ∈ Ioc a b, (w y : ℂ) * z y = g a +
      ∑ i ∈ Ico a b, ((w (i + 1 + 1) - w (i + 1) : ℝ) : ℂ) * s (i + 1) := by
    have hg : g a = ∑ i ∈ Ico a b, (-g (i + 1) - -g i) := by
      rw [sum_Ico_sub (fun i => -g i) hab]
      simp [g, s]
    rw [hg, ← sum_add_distrib, ← show Ico (a + 1) (b + 1) = Ioc a b from
      Ico_succ_succ_eq_Ioc .., ← sum_Ico_add' _ a b 1]
    refine sum_congr rfl fun i hi => ?_
    have hs : s i = z (i + 1) + s (i + 1) := by
      unfold s
      rw [← sum_Ioc_consecutive z (Nat.le_succ i) (mem_Ico.mp hi).2]
      simp
    dsimp [g]
    rw [hs, Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hg : ‖g a‖ ≤ w (a + 1) * K := by
    rw [show g a = _ * s a from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hz a (mem_Icc.mpr ⟨le_rfl, hab⟩)) hw
  have ht : ‖∑ i ∈ Ico a b, ((w (i + 1 + 1) - w (i + 1) : ℝ) : ℂ) * s (i + 1)‖ ≤
      (w (b + 1) - w (a + 1)) * K := by
    rw [← sum_Ico_sub (fun i => w (i + 1)) hab, sum_mul]
    refine norm_sum_le_of_le _ fun i hi => ?_
    have hd := sub_nonneg.mpr (hm i hi)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hz (i + 1) (by
      simp only [mem_Ico, mem_Icc] at *; omega)) hd
  exact (add_le_add hg ht).trans (le_of_eq (by ring))

/-- Suppose `P ≥ 1` and `L ≥ 1 + log(2P)`. For a phase with
`FactorCancellation P M Q`, take first coefficients supported up to `M`
and bounded in absolute value by `L` on `[1,2P]`. If the second weight
is nondecreasing on all positive integers and in `[0,L]` on `[1,2P+1]`,
the sum has norm at most `L³ P / Q²`. -/
theorem typeI_bound {P M : ℕ} {Q L : ℝ} {z : ℕ → ℂ}
    (hp : 1 ≤ P) (hl : 1 + Real.log (2 * P) ≤ L) (hz : FactorCancellation P M Q z)
    {A B : ℕ → ℝ} (ha : ∀ x ∈ Icc 1 (2 * P), |A x| ≤ L)
    (hs : ∀ x, M < x → A x = 0) (hb : ∀ y ∈ Icc 1 (2 * P + 1), 0 ≤ B y ∧ B y ≤ L)
    (hm : ∀ i : ℕ, B (i + 1) ≤ B (i + 1 + 1)) :
    ‖boxSum P (Icc 1 (2 * P)) A B z‖ ≤ L ^ 3 * P / Q ^ 2 := by
  have hl' : 0 ≤ L := (by
    have hp' : 1 ≤ (P : ℝ) := by exact_mod_cast hp
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * (P : ℝ))] : 0 ≤ 1 + Real.log (2 * P)).trans hl
  have he (x : ℕ) (hx : x ∈ Icc 1 (2 * P)) :
      ‖∑ y ∈ Icc 1 (2 * P), (A x : ℂ) * B y * window P z (x * y)‖ ≤
        L ^ 2 * P / Q ^ 2 * (x : ℝ)⁻¹ := by
    by_cases h : x ≤ M
    · have hx' := (mem_Icc.mp hx).1
      have hd : P / x ≤ 2 * P / x := Nat.div_le_div_right (by omega)
      have hh := Nat.div_le_self (2 * P) x
      simp only [mul_assoc, ← mul_sum]
      rw [window_interval P hx' (fun y => B y) z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw := weighted hd B (fun y => z (x * y)) (K := P / (x : ℝ) / Q ^ 2)
        (hb _ (mem_Icc.mpr ⟨Nat.le_add_left _ _, Nat.succ_le_succ (hd.trans hh)⟩)).1
        (fun i _ => hm i)
        (fun i hi => hz.line x (mem_Icc.mpr ⟨hx', h⟩) i _ (mem_Icc.mp hi).1 le_rfl)
      refine (mul_le_mul (ha x hx) (hw.trans (mul_le_mul_of_nonneg_right
        (hb _ (mem_Icc.mpr ⟨Nat.le_add_left _ _, Nat.succ_le_succ hh⟩)).2 (by positivity)))
        (norm_nonneg _) hl').trans ?_
      exact le_of_eq (by ring)
    · simp only [hs x (by omega), Complex.ofReal_zero, zero_mul, sum_const_zero, norm_zero]
      positivity
  refine (norm_sum_le_of_le _ he).trans ?_
  rw [← mul_sum]
  have hh : ∑ x ∈ Icc 1 (2 * P), (x : ℝ)⁻¹ ≤ L := by
    have hu := harmonic_le_one_add_log (2 * P)
    rw [harmonic_eq_sum_Icc] at hu
    push_cast at hu
    exact hu.trans hl
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L ^ 2 * P / Q ^ 2)).trans
    (le_of_eq (by ring))

end MathlibExt.NumberTheory.SquarefreeBinomial
