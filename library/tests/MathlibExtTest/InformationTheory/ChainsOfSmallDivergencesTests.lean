/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChainsOfSmallDivergences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for chains of small divergences

* One step: the identity of the tilts is the divergence of the step.
* Two answers and two equal steps: the tilts `(1/2, 1/2)`, `(1/3, 2/3)` and `(1/5, 4/5)`.
* The three laws with second answers `1/1000`, `1/8` and `1/2`: two steps of divergence at most
  `1/2` and a total divergence of at least `2`; and the theorem for `ε = 1/2` and `M = 2`.
* Equal laws: no divergence and no total variation.
-/

open Finset
open Real (log exp)
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.InformationTheory.ChainsOfSmallDivergences

namespace MathlibExtTest.InformationTheory.ChainsOfSmallDivergences

/-! ### One step -/

-- With one step the identity says nothing more than the divergence of that step.
example {Y : Type*} [Fintype Y] (p₀ r : Y → ℝ) (hp₀ : ∀ y, 0 ≤ p₀ y) (hZ : 0 < ∑ y, p₀ y)
    (s : ℕ → ℝ) :
    ∑ y, tilt p₀ r (s 1) y * log (tilt p₀ r (s 1) y / tilt p₀ r (s 0) y) =
      ∑ y, tilt p₀ r (s 1) y * log (tilt p₀ r (s 1) y / tilt p₀ r (s 0) y) +
        (s 0 - s 0) / (s 1 - s 0) * 0 := by
  have h := (klDiv_tilt_eq_sum hp₀ hZ r s 1).1
  simp only [range_one, sum_singleton, sub_self, zero_div, zero_mul, add_zero] at h ⊢

/-! ### Two answers and two equal steps -/

private noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def score : Fin 2 → ℝ := ![0, 1]

-- The tilts of the uniform law by the score `(0, 1)` at the strengths `0`, `log 2` and `2 log 2`.
private theorem tilts :
    tilt half score 0 = ![1 / 2, 1 / 2] ∧ tilt half score (log 2) = ![1 / 3, 2 / 3] ∧
      tilt half score (2 * log 2) = ![1 / 5, 4 / 5] := by
  have h2 : exp (2 * log 2) = 4 := by
    rw [show (2 : ℝ) * log 2 = log 2 + log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;> funext y <;> fin_cases y <;>
    simp [tilt, half, score, Fin.sum_univ_two, Real.exp_log, h2] <;> norm_num

-- The divergence of the last law from the first is the divergence of the first step plus twice
-- the forward divergence of the second step and once its backward divergence.
example :
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    D ![1 / 5, 4 / 5] ![1 / 2, 1 / 2] = D ![1 / 3, 2 / 3] ![1 / 2, 1 / 2] +
      (2 * D ![1 / 5, 4 / 5] ![1 / 3, 2 / 3] + D ![1 / 3, 2 / 3] ![1 / 5, 4 / 5]) := by
  intro D
  have hp₀ : ∀ y, 0 ≤ half y := fun y ↦ by fin_cases y <;> simp [half]
  have hZ : 0 < ∑ y, half y := by simp [half, Fin.sum_univ_two]
  obtain ⟨-, h⟩ := klDiv_tilt_eq_sum hp₀ hZ score (fun i ↦ i * log 2) 2
  obtain ⟨h2, -, -⟩ := h (log 2) fun i _ ↦ by push_cast; ring
  obtain ⟨t0, t1, t2⟩ := tilts
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, Nat.cast_ofNat] at h2
  rw [t2, t0, t1] at h2
  have e2 : ((1 + 1 : ℕ) : ℝ) * log 2 = 2 * log 2 := by norm_num
  rw [e2, t2] at h2
  simp only [D]
  linarith [h2]

/-! ### Two small steps that go far -/

-- The second answers have probabilities `1/1000`, `1/8` and `1/2`: the two steps have
-- divergences at most `1/2`, and the last law is at divergence at least `2` from the first.
example :
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p q ↦ ∑ y, p y * log (p y / q y)
    D ![7 / 8, 1 / 8] ![999 / 1000, 1 / 1000] ≤ 1 / 2 ∧
      D ![1 / 2, 1 / 2] ![7 / 8, 1 / 8] ≤ 1 / 2 ∧
      2 ≤ D ![1 / 2, 1 / 2] ![999 / 1000, 1 / 1000] := by
  intro D
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- `8 D = log (125 (875/999)^7) ≤ 4`.
    have hlt : (125 : ℝ) * (875 / 999) ^ 7 ≤ exp 4 := by
      rw [h4]
      have : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := by
        exact pow_le_pow_left₀ (by norm_num) he1.le 4
      nlinarith [this]
    have hl := Real.log_le_log (by norm_num) hlt
    rw [Real.log_exp, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hl
    simp only [D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (7 / 8 : ℝ) / (999 / 1000) = 875 / 999 := by norm_num
    have e2 : (1 / 8 : ℝ) / (1 / 1000) = 125 := by norm_num
    rw [e1, e2]
    push_cast at hl
    linarith
  · -- `2 D = log (16/7) ≤ 1`.
    have hl := Real.log_le_log (by norm_num) (show (16 / 7 : ℝ) ≤ exp 1 by linarith)
    rw [Real.log_exp] at hl
    simp only [D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (1 / 2 : ℝ) / (7 / 8) = 4 / 7 := by norm_num
    have e2 : (1 / 2 : ℝ) / (1 / 8) = 4 := by norm_num
    rw [e1, e2]
    have e3 : log (16 / 7 : ℝ) = log (4 / 7) + log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  · -- `2 D = log (250000/999) ≥ 4`.
    have hlt : exp 4 ≤ (250000 : ℝ) / 999 := by
      rw [h4]
      have : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he2.le 4
      nlinarith [this]
    have hl := Real.log_le_log (Real.exp_pos 4) hlt
    rw [Real.log_exp] at hl
    simp only [D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e1 : (1 / 2 : ℝ) / (999 / 1000) = 500 / 999 := by norm_num
    have e2 : (1 / 2 : ℝ) / (1 / 1000) = 500 := by norm_num
    rw [e1, e2]
    have e3 : log (250000 / 999 : ℝ) = log (500 / 999) + log 500 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith

-- The theorem for `ε = 1/2` and `M = 2`.
example : ∃ p₀ p₁ p₂ : Fin 2 → ℝ,
    ∑ y, p₁ y * log (p₁ y / p₀ y) ≤ 1 / 2 ∧ ∑ y, p₂ y * log (p₂ y / p₁ y) ≤ 1 / 2 ∧
      2 ≤ ∑ y, p₂ y * log (p₂ y / p₀ y) := by
  obtain ⟨p₀, p₁, p₂, -, -, -, -, -, -, h1, h2, h3⟩ :=
    exists_two_small_steps_far (ε := 1 / 2) (by norm_num) 2
  exact ⟨p₀, p₁, p₂, h1, h2, h3⟩

/-! ### Equal laws -/

-- A chain of equal laws has total variation `0` from its first law.
example {Y : Type*} [Fintype Y] (q : Y → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (T : ℕ) :
    tvDist q q ≤ 0 := by
  have h := (tvDist_le_sum_sqrt_klDiv (fun _ ↦ q) T (fun _ _ ↦ hq0) (fun _ _ ↦ hq1)
    (fun _ _ _ h ↦ h)).1
  have hz : ∀ y, q y * log (q y / q y) = 0 := fun y ↦ by
    rcases eq_or_ne (q y) 0 with h0 | h0
    · simp [h0]
    · simp [div_self h0]
  simp only [hz, sum_const_zero, zero_div, Real.sqrt_zero, sum_const_zero] at h
  exact h

end MathlibExtTest.InformationTheory.ChainsOfSmallDivergences
