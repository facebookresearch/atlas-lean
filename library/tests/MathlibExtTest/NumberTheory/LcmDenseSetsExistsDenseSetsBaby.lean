/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LcmDenseSetsExistsDenseSetsBaby
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the baby dense-set construction

At the centers of the windows, the harmonic sums grow and the gcd-defect bounds hold.
The second example keeps the constructed family fixed as the error tolerance varies.
-/

open MetaMathlibExt

private lemma center_scale (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : a ≤ k) :
    truncLog2 (Real.exp (Real.exp (((k : ℝ) / a) ^ 2))) ^ (1 / 2 : ℝ) = k / a := by
  have hr : 1 ≤ (k : ℝ) / a := (le_div_iff₀ ha).mpr (by simpa using hk)
  have hs : 1 ≤ ((k : ℝ) / a) ^ 2 := by nlinarith
  have he : 1 ≤ Real.exp (((k : ℝ) / a) ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  rw [truncLog2, truncLog, truncLog, Real.log_exp, max_eq_left he,
    Real.log_exp, max_eq_left hs, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) / a)]

-- Both output conjuncts hold at every sufficiently large center, and the sum grows.
example : ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ → Set ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let x := Real.exp (Real.exp ((k : ℝ) ^ 2))
      (∃ e : ℝ, |e| ≤ 1 / 4 ∧ recipSumUpTo (A k) x =
        Real.exp ((1 / 2 + e) * (k : ℝ) * truncLog3 x)) ∧
      Real.exp ((k : ℝ) / 4) ≤ recipSumUpTo (A k) x ∧
      lcmDefect (A k) x ≤ C * (Real.exp (Real.exp 2) - 1 + 1 / 4) := by
  obtain ⟨C, hC, h⟩ := exists_dense_sets_baby
  obtain ⟨A, hA⟩ := h 1 (by norm_num)
  obtain ⟨δ, hδ, k₀, hk₀⟩ := hA (1 / 4) (by norm_num)
  refine ⟨C, hC, A, δ, hδ, max k₀ 1, le_max_right _ _, fun k hk => ?_⟩
  dsimp only
  let x := Real.exp (Real.exp ((k : ℝ) ^ 2))
  have hk₁ : 1 ≤ k := (le_max_right k₀ 1).trans hk
  have hscale : truncLog2 x ^ (1 / 2 : ℝ) = k := by
    simpa [x] using center_scale 1 (by norm_num) k (by exact_mod_cast hk₁)
  have hw : |1 * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k := by
    rw [hscale, one_mul, sub_self, abs_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg k)
  obtain ⟨⟨e, he, hsum⟩, hdefect⟩ :=
    hk₀ k ((le_max_left _ _).trans hk) x (Real.exp_pos _) hw
  rw [hscale] at hsum
  refine ⟨⟨e, he, hsum⟩, ?_, ?_⟩
  · rw [hsum]
    apply Real.exp_le_exp.mpr
    have he' : 1 / 4 ≤ 1 / 2 + e := by linarith [(abs_le.mp he).1]
    calc
      (k : ℝ) / 4 = (1 / 4) * k := by ring
      _ ≤ (1 / 2 + e) * k := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg k)
      _ ≤ (1 / 2 + e) * k * truncLog3 x :=
        le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg k))
          (one_le_truncLog _)
  · simpa only [one_pow, mul_one] using hdefect

-- With parameter two, every positive tolerance gives nonempty sets at large centers.
example : ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ → Set ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let x := Real.exp (Real.exp (((k : ℝ) / 2) ^ 2))
      A k ≠ ∅ ∧ lcmDefect (A k) x ≤
        C * (Real.exp (Real.exp 2 * 4) - 1 + ε) := by
  obtain ⟨C, hC, h⟩ := exists_dense_sets_baby
  obtain ⟨A, hA⟩ := h 2 (by norm_num)
  refine ⟨C, hC, A, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, k₀, hk₀⟩ := hA ε hε
  refine ⟨max k₀ 2, le_max_right _ _, fun k hk => ?_⟩
  dsimp only
  let x := Real.exp (Real.exp (((k : ℝ) / 2) ^ 2))
  have hk₂ : 2 ≤ k := (le_max_right k₀ 2).trans hk
  have hscale : truncLog2 x ^ (1 / 2 : ℝ) = k / 2 :=
    center_scale 2 (by norm_num) k (by exact_mod_cast hk₂)
  have hw : |2 * truncLog2 x ^ (1 / 2 : ℝ) - k| ≤ δ * k := by
    rw [hscale, show (2 : ℝ) * ((k : ℝ) / 2) = k by ring, sub_self, abs_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg k)
  obtain ⟨⟨e, _, hsum⟩, hdefect⟩ :=
    hk₀ k ((le_max_left _ _).trans hk) x (Real.exp_pos _) hw
  refine ⟨?_, ?_⟩
  · intro hempty
    have hpos : 0 < recipSumUpTo (A k) x := hsum.symm ▸ Real.exp_pos _
    simp [hempty] at hpos
  · simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hdefect
