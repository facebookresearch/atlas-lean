/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SmallDivergenceSteps
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small divergence steps and the probability of an event: examples

* `δ = 0`: one update cannot change the probability of any event.
* Two fair coins: the divergence is `0` and the bound of one update is `0`.
* From `p = 1/10000` to `1/2` with `δ = 1/100`: at least `8` updates are needed, and `16` updates
  are enough when the old law comes first.
* From `p = 0`: `16` updates are enough for `δ = 1/100`, and one update for `δ = 4`.
* From `p = 1/4` to `1/2` with the new law first: `8` updates are enough for `δ = 1/100`.
* One update from `p = 1/10000` to `1/2` needs `KL(new ‖ old) > 1/100`.
* One update from `1/4` with `KL(new ‖ old) ≤ 1/100` gives at most `9/25`.
* `n = 0` and `p = 1/2`: both constructions apply, and no update is made.
* One update from `1/4` to `1/2` needs `KL(new ‖ old) ≥ log (4/3) / 2`.
-/

namespace MathlibExtTest.SmallDivergenceSteps

open MathlibExt.InformationTheory MeasureTheory ProbabilityTheory
open Real (arcsin sin)
open scoped Real

-- `δ = 0`: one update cannot change the probability of any event.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    (h : InformationTheory.klDiv P Q ≤ 0) : P.real A = Q.real A := by
  have h1 := (abs_arcsin_sqrt_sub_le P Q hA (δ := 0) (Or.inl (by simpa using h))).2
  rw [Real.sqrt_zero, abs_nonpos_iff, sub_eq_zero] at h1
  have := congrArg (· ^ 2) h1
  simpa [Real.sq_sqrt measureReal_nonneg] using this

-- Two fair coins: the divergence is `0`, and so is the bound of one update.
example : |arcsin √((bernoulliMeasure true false
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real {true}) -
    arcsin √((bernoulliMeasure true false
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real {true})| ≤ √0 :=
  (abs_arcsin_sqrt_sub_le _ _ (measurableSet_singleton true)
    (Or.inl (by rw [InformationTheory.klDiv_self]; simp))).1

-- From `p = 1/10000` to `1/2` with `δ = 1/100`: at least `8` updates are needed.
example {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    {A : Set Ω} (hA : MeasurableSet A) (n : ℕ)
    (hstep : ∀ k < n, InformationTheory.klDiv (P k) (P (k + 1)) ≤ ENNReal.ofReal (1 / 100) ∨
      InformationTheory.klDiv (P (k + 1)) (P k) ≤ ENNReal.ofReal (1 / 100))
    (h0 : (P 0).real A = 1 / 10000) (hn : 1 / 2 ≤ (P n).real A) : 8 ≤ n := by
  have h := (abs_arcsin_sqrt_sub_le_of_chain P hA n hstep).2.2 hn
  have hs1 : √(1 / 10000 : ℝ) = 1 / 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hs2 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  rw [h0, hs1, hs2] at h
  -- `arcsin (1/100) ≤ 1/50`
  have harc : arcsin (1 / 100) ≤ 1 / 50 := by
    have hsin : (1 : ℝ) / 100 ≤ sin (1 / 50) := by
      have := Real.sin_gt_sub_cube (x := (1 : ℝ) / 50) (by norm_num)
      linarith [show (1 : ℝ) / 50 - (1 / 50) ^ 3 / 6 ≥ 1 / 100 by norm_num]
    calc arcsin (1 / 100) ≤ arcsin (sin (1 / 50)) := Real.arcsin_le_arcsin hsin
      _ = 1 / 50 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hpi := Real.pi_gt_d2
  have : (7 : ℝ) < n := by nlinarith
  exact_mod_cast this

-- From `p = 1/10000` to `1/2` with `δ = 1/100`: `16` updates are enough when the old law comes
-- first.
example : ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
    (P 0).real {true} = 1 / 10000 ∧ (P 16).real {true} = 1 / 2 ∧
    ∀ k < 16, InformationTheory.klDiv (P k) (P (k + 1)) ≤ ENNReal.ofReal (1 / 100) := by
  have hs2 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hθ := Real.arcsin_nonneg.2 (Real.sqrt_nonneg (1 / 10000 : ℝ))
  obtain ⟨P, hP, -, h0, h1, h2⟩ := exists_equal_angle_steps (p := 1 / 10000) (δ := 1 / 100)
    (by norm_num) (by norm_num) 16 (by rw [hs2]; push_cast; linarith [Real.pi_lt_d2])
  exact ⟨P, hP, h0, h1, h2⟩

-- From `p = 0`: `16` updates are enough for `δ = 1/100`.
example : ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
    (P 0).real {true} = 0 ∧ (P 16).real {true} = 1 / 2 ∧
    ∀ k < 16, InformationTheory.klDiv (P k) (P (k + 1)) ≤ ENNReal.ofReal (1 / 100) := by
  have hs2 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  obtain ⟨P, hP, -, h0, h1, h2⟩ := exists_equal_angle_steps (p := 0) (δ := 1 / 100)
    le_rfl (by norm_num) 16 (by
      rw [hs2, Real.sqrt_zero, Real.arcsin_zero]; push_cast; linarith [Real.pi_lt_d2])
  exact ⟨P, hP, h0, h1, h2⟩

-- From `p = 0`: one update is enough for `δ = 4`.
example : ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
    (P 0).real {true} = 0 ∧ (P 1).real {true} = 1 / 2 ∧
    InformationTheory.klDiv (P 0) (P 1) ≤ ENNReal.ofReal 4 := by
  have hs : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  obtain ⟨P, hP, -, h0, h1, h2⟩ := exists_equal_angle_steps (p := 0) (δ := 4)
    le_rfl (by norm_num) 1 (by
      rw [hs, Real.sqrt_zero, Real.arcsin_zero]; push_cast; linarith [Real.pi_lt_four])
  exact ⟨P, hP, h0, h1, h2 0 one_pos⟩

-- From `p = 1/4` to `1/2` with the new law first: `8` updates are enough for `δ = 1/100`.
example : ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
    (P 0).real {true} = 1 / 4 ∧ (P 8).real {true} = 1 / 2 ∧
    ∀ k < 8, InformationTheory.klDiv (P (k + 1)) (P k) ≤ ENNReal.ofReal (1 / 100) := by
  have hs2 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hθ : arcsin √(1 / 4 : ℝ) = π / 6 := by
    have : √(1 / 4 : ℝ) = sin (π / 6) := by
      rw [Real.sin_pi_div_six, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    rw [this, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  obtain ⟨P, hP, -, h0, h1, h2⟩ := exists_equal_angle_steps_rev (p := 1 / 4) (δ := 1 / 100)
    (by norm_num) (by norm_num) 8 (by rw [hs2, hθ]; push_cast; linarith [Real.pi_lt_d2])
    (by rw [hs2, hθ]; linarith [Real.pi_gt_three])
  exact ⟨P, hP, h0, h1, h2⟩

-- One update from `p = 1/10000` to `1/2` needs `KL(new ‖ old) > 1/100`.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) (hP : P.real A = 1 / 2)
    (hQ : Q.real A = 1 / 10000) : ¬ InformationTheory.klDiv P Q ≤ ENNReal.ofReal (1 / 100) := by
  intro h
  have h1 := (klDiv_ge_of_measureReal_eq_half P Q hA hP hQ (by norm_num) (by norm_num)).2
    (1 / 100) (by norm_num) h
  have h2 := Real.add_one_le_exp (-2 * (1 / 100 : ℝ))
  linarith

-- From `P(A) = 1/4`, one update to a law `Q` with `KL(Q ‖ P) ≤ 1/100` gives `Q(A) ≤ 9/25`.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) (hP : P.real A = 1 / 4)
    (h : InformationTheory.klDiv Q P ≤ ENNReal.ofReal (1 / 100)) : Q.real A ≤ 9 / 25 := by
  have h1 := (abs_arcsin_sqrt_sub_le P Q hA (Or.inr h)).2
  have hs1 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hs2 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  rw [hP, hs1, hs2] at h1
  have h2 := (abs_le.1 h1).1
  have h3 := Real.sq_sqrt (measureReal_nonneg (μ := Q) (s := A))
  nlinarith [Real.sqrt_nonneg (Q.real A)]

-- `n = 0`, `p = 1/2` and `δ = 0`: both constructions apply, and no update is made.
example : (∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
      (P 0).real {true} = 1 / 2) ∧
    ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧ (P 0).real {true} = 1 / 2 := by
  have hθ : arcsin √(1 / 2 : ℝ) = π / 4 := by
    have : √(1 / 2 : ℝ) = sin (π / 4) := by
      rw [Real.sin_pi_div_four, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [this, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  obtain ⟨P, hP, -, h0, -, -⟩ := exists_equal_angle_steps (p := 1 / 2) (δ := 0)
    (by norm_num) le_rfl 0 (by rw [hθ]; simp)
  obtain ⟨Q, hQ, -, h0', -, -⟩ := exists_equal_angle_steps_rev (p := 1 / 2) (δ := 0)
    (by norm_num) le_rfl 0 (by rw [hθ]; simp) (by rw [hθ, Real.sqrt_zero]; positivity)
  exact ⟨⟨P, hP, h0⟩, ⟨Q, hQ, h0'⟩⟩

-- From `p = 1/4` to `1/2` in one update with the new law first: the relative entropy is at least
-- `log (4/3) / 2`.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) (hP : P.real A = 1 / 2)
    (hQ : Q.real A = 1 / 4) :
    ENNReal.ofReal (Real.log (4 / 3) / 2) ≤ InformationTheory.klDiv P Q := by
  have h := (klDiv_ge_of_measureReal_eq_half P Q hA hP hQ (by norm_num) (by norm_num)).1
  norm_num at h ⊢
  exact h

end MathlibExtTest.SmallDivergenceSteps
