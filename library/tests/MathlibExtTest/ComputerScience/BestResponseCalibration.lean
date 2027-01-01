/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.BestResponseCalibration

/-!
# Tests for best responses to calibrated forecasts

This module tests `swapRegret_bestResponse_le_two_mul_calibrationError` on a concrete
three-round instance with two forecast values and both outcomes
(`bestResponseCalibration_three_rounds`), and derives the perfectly-calibrated corollary
(`swapRegret_nonpos_of_perfectly_calibrated`).
-/

open scoped BigOperators

namespace MathlibExtTest.ComputerScience.BestResponseCalibration

/-- Three rounds of forecasts over two distinct values. -/
private noncomputable def pEx : Fin 3 → ℝ :=
  fun t => if t = 0 then 1 / 2 else if t = 1 then 1 / 2 else 0

/-- Outcomes with both values present. -/
private def yEx : Fin 3 → Bool := fun t => if t = 1 then false else true

/-- Utilities rewarding matching the outcome. -/
private def uEx : Bool → Bool → ℝ := fun a b => if a = b then 1 else 0

open scoped Classical in
/-- Best response with a tie at `1 / 2`. -/
private noncomputable def bestEx : ℝ → Bool := fun v => if 1 / 2 ≤ v then true else false

private theorem pEx_zero : pEx 0 = 1 / 2 := by simp [pEx]

private theorem pEx_one : pEx 1 = 1 / 2 := by simp [pEx]

private theorem pEx_two : pEx 2 = 0 := by simp [pEx]

private theorem uEx_true_true : uEx true true = 1 := by simp [uEx]

private theorem uEx_true_false : uEx true false = 0 := by simp [uEx]

private theorem uEx_false_true : uEx false true = 0 := by simp [uEx]

private theorem uEx_false_false : uEx false false = 1 := by simp [uEx]

private theorem bestEx_half : bestEx (1 / 2) = true := by
  simp only [bestEx]
  rw [ite_eq_left (by norm_num)]

private theorem bestEx_zero : bestEx 0 = false := by
  simp only [bestEx]
  rw [ite_eq_right (by norm_num)]

private theorem hpEx : ∀ t, pEx t ∈ Set.Icc 0 1 := by
  intro t
  simp only [pEx, Set.mem_Icc]
  split_ifs <;> norm_num

private theorem huEx : ∀ a b, uEx a b ∈ Set.Icc 0 1 := by
  intro a b
  simp only [uEx, Set.mem_Icc]
  split_ifs <;> norm_num

open scoped Classical in
private theorem hbestEx : ∀ v ∈ Finset.univ.image pEx, ∀ a,
    v * uEx a true + (1 - v) * uEx a false ≤
      v * uEx (bestEx v) true + (1 - v) * uEx (bestEx v) false := by
  intro v hv a
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv
  fin_cases t
  · change pEx 0 * uEx a true + (1 - pEx 0) * uEx a false ≤
        pEx 0 * uEx (bestEx (pEx 0)) true + (1 - pEx 0) * uEx (bestEx (pEx 0)) false
    cases a
    · simp only [pEx_zero, bestEx_half, uEx_true_true, uEx_true_false,
        uEx_false_true, uEx_false_false]
      norm_num
    · simp only [pEx_zero, bestEx_half, uEx_true_true, uEx_true_false]
      norm_num
  · change pEx 1 * uEx a true + (1 - pEx 1) * uEx a false ≤
        pEx 1 * uEx (bestEx (pEx 1)) true + (1 - pEx 1) * uEx (bestEx (pEx 1)) false
    cases a
    · simp only [pEx_one, bestEx_half, uEx_true_true, uEx_true_false,
        uEx_false_true, uEx_false_false]
      norm_num
    · simp only [pEx_one, bestEx_half, uEx_true_true, uEx_true_false]
      norm_num
  · change pEx 2 * uEx a true + (1 - pEx 2) * uEx a false ≤
        pEx 2 * uEx (bestEx (pEx 2)) true + (1 - pEx 2) * uEx (bestEx (pEx 2)) false
    cases a
    · simp only [pEx_two, bestEx_zero, uEx_false_true, uEx_false_false]
      norm_num
    · simp only [pEx_two, bestEx_zero, uEx_true_true, uEx_true_false,
        uEx_false_true, uEx_false_false]
      norm_num

open scoped Classical in
/-- The bound on a three-round instance with two forecast values and both outcomes. -/
private theorem bestResponseCalibration_three_rounds :
    MathlibExt.GameTheory.Regret.swapRegret (fun t => Pi.single (bestEx (pEx t)) 1)
        (fun t a => 1 - uEx a (yEx t))
      ≤ 2 * ∑ v ∈ Finset.univ.image pEx,
        |((Finset.univ.filter fun t => pEx t = v ∧ yEx t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => pEx t = v).card : ℝ)| :=
  MathlibExt.GameTheory.Regret.swapRegret_bestResponse_le_two_mul_calibrationError
    yEx pEx uEx bestEx hpEx huEx hbestEx

open scoped Classical in
/-- With a fixed best-response selector and utilities in `[0, 1]`, perfect calibration gives zero
swap regret. The statement is `≤ 0`; swap regret is nonnegative, since the identity is a swap. -/
private theorem swapRegret_nonpos_of_perfectly_calibrated {A : Type*} [Fintype A]
    [DecidableEq A] [Nonempty A] {T : ℕ} (y : Fin T → Bool) (p : Fin T → ℝ)
    (u : A → Bool → ℝ) (best : ℝ → A)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false)
    (hcal : ∑ v ∈ Finset.univ.image p,
      |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
        v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| = 0) :
    MathlibExt.GameTheory.Regret.swapRegret (fun t => Pi.single (best (p t)) 1)
        (fun t a => 1 - u a (y t)) ≤ 0 := by
  have h := MathlibExt.GameTheory.Regret.swapRegret_bestResponse_le_two_mul_calibrationError
    y p u best hp hu hbest
  rw [hcal] at h
  simpa using h

end MathlibExtTest.ComputerScience.BestResponseCalibration
