/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.NearlyRedundantTravelTimes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Nearly redundant travel-time checks

Concrete consumers of `PhyslibExt.EarthScience.NearlyRedundantTravelTimes`:
slownesses `s₁ = 2`, `s₂ = 3` with extra length `ε = 2`, exact times
`t = [5, 11]`, the in-interval perturbation `δ = 2` and the out-of-interval
perturbation `δ = 10`.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Exact times and recovery
- B. In-interval perturbation
- C. Out-of-interval perturbation

## iv. References

- `PhyslibExt.EarthScience.NearlyRedundantTravelTimes`
-/

namespace PhyslibExtTest.EarthScience.NearlyRedundantTravelTimes

/-- Exact times for `s₁ = 2`, `s₂ = 3`, `ε = 2`: `t = [5, 11]`. -/
example : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 0 = 5 ∧
    (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 1 = 11 := by
  obtain ⟨h0, h1, _, _⟩ :=
    EarthScience.nearly_redundant_travel_time_recovery (s₁ := 2) (s₂ := 3)
      (ε := 2) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · norm_num [h0]
  · norm_num [h1]

/-- Exact recovery for `s₁ = 2`, `s₂ = 3`, `ε = 2`: the model recovered from
the exact times `[5, 11]` by the recovery formulas is `[2, 3]`. -/
example : ∃ r : Fin 2 → ℝ,
    Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) r
      = ![5, 11] ∧
    r 1 = (11 - 5) / 2 ∧ r 0 = 5 - r 1 ∧ r = ![2, 3] := by
  obtain ⟨h0, h1, hexact, _⟩ :=
    EarthScience.nearly_redundant_travel_time_recovery (s₁ := 2) (s₂ := 3)
      (ε := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hsol, hr1, hr0, huniq⟩ := hexact
  have e0 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 0 = 5 := by
    rw [h0]
    norm_num
  have e1 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 1 = 11 := by
    rw [h1]
    norm_num
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · rw [hsol]
    ext i
    fin_cases i
    · simp only [Fin.mk_zero, Matrix.cons_val_zero]
      exact e0
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact e1
  · rw [hr1, e1, e0]
  · rw [hr0, e0]
  · have h2r : ![2, 3] = r := huniq ![2, 3] rfl
    exact h2r.symm

/-- Exact-time uniqueness: any model matching the exact times is `[2, 3]`. -/
example (q : Fin 2 → ℝ)
    (hq : Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) q
      = Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
        ![2, 3]) :
    q = ![2, 3] := by
  obtain ⟨_, _, hexact, _⟩ :=
    EarthScience.nearly_redundant_travel_time_recovery (s₁ := 2) (s₂ := 3)
      (ε := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, _, _, _, huniq⟩ := hexact
  have hqr : q = r := huniq q hq
  have h2r : ![2, 3] = r := huniq ![2, 3] rfl
  rw [hqr, ← h2r]

/-- In-interval perturbation `δ = 2`: the recovered model shifts by `[-1, 1]`
and stays positive. -/
example : ∃ r : Fin 2 → ℝ,
    Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) r
      = ![5, 13] ∧
    r - ![2, 3] = ![-1, 1] ∧ (0 < r 0 ∧ 0 < r 1) := by
  obtain ⟨h0, h1, _, hpert⟩ :=
    EarthScience.nearly_redundant_travel_time_recovery (s₁ := 2) (s₂ := 3)
      (ε := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hsol, _, hdiff, hpos⟩ := hpert 2
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hsol]
    have e0 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
        ![2, 3]) 0 = 5 := by
      rw [h0]
      norm_num
    have e1 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
        ![2, 3]) 1 + 2 = 13 := by
      rw [h1]
      norm_num
    rw [e0, e1]
  · rw [hdiff]
    ext i
    fin_cases i
    · simp only [Fin.mk_zero, Matrix.cons_val_zero]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · exact hpos.mpr ⟨by norm_num, by norm_num⟩

/-- Out-of-interval perturbation `δ = 10`: the recovered model shifts by
`[-5, 5]`, and every model matching the perturbed times `[5, 21]` leaves the
positive orthant. -/
example : (∃ r : Fin 2 → ℝ,
    Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) r
      = ![5, 21] ∧
    r - ![2, 3] = ![-5, 5]) ∧
    ∀ q : Fin 2 → ℝ,
      Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) q
        = ![5, 21] →
      ¬(0 < q 0 ∧ 0 < q 1) := by
  obtain ⟨h0, h1, _, hpert⟩ :=
    EarthScience.nearly_redundant_travel_time_recovery (s₁ := 2) (s₂ := 3)
      (ε := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hsol, huniq, hdiff, hpos⟩ := hpert 10
  have e0 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 0 = 5 := by
    rw [h0]
    norm_num
  have e1 : (Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ)
      ![2, 3]) 1 + 10 = 21 := by
    rw [h1]
    norm_num
  have hsys : Matrix.mulVec (!![1, 1; 1, 1 + 2] : Matrix (Fin 2) (Fin 2) ℝ) r
      = ![5, 21] := by
    rw [hsol, e0, e1]
  have hshift : r - ![2, 3] = ![-5, 5] := by
    rw [hdiff]
    ext i
    fin_cases i
    · simp only [Fin.mk_zero, Matrix.cons_val_zero]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  refine ⟨⟨r, hsys, hshift⟩, ?_⟩
  intro q hq
  have hqr : q = r := huniq q (by rw [← hsys, hsol] at hq; exact hq)
  rw [hqr, hpos]
  norm_num

end PhyslibExtTest.EarthScience.NearlyRedundantTravelTimes
