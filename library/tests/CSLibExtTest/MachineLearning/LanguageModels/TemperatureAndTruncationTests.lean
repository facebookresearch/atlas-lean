/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LanguageModels.TemperatureAndTruncation

/-!
# Temperature and truncation: examples

* The level `1` keeps every answer, for every positive weights and so for every temperature.
* One answer: top-p keeps it for `0 < c ≤ 1`, and the size is `0` for `c ≤ 0` and for `c > 1`.
* The two examples of the module, and the comparison of the theorem in the second one.
* Min-p on the weights `9/16, 4/16, 1/16, 1/16, 1/16` with the threshold `1/2` after the
  temperature `2`: the second answer is kept since `(1/2)² · 9/16 ≤ 4/16`.
* Top-k: the two most probable answers stay the two most probable ones after the temperature.
-/

namespace CSLibExtTest.MachineLearning.TemperatureAndTruncation

open MathlibExt (powerLaw IsTopSet)
open Cslib.MachineLearning.TemperatureAndTruncation Finset

/-! ### The level `1` -/

-- For positive weights, top-p at the level `1` keeps every answer.
theorem topPSize_one {Y : Type*} [Fintype Y] {q : Y → ℝ} (hq : ∀ y, 0 < q y) :
    topPSize q 1 = Fintype.card Y := by
  classical
  refine le_antisymm (Nat.sInf_le ⟨Finset.univ, fun y _ z hz ↦ absurd (Finset.mem_univ z) hz,
    Finset.card_univ, by simp⟩) (le_csInf ⟨_, Finset.univ, fun y _ z hz ↦
      absurd (Finset.mem_univ z) hz, Finset.card_univ, by simp⟩ ?_)
  rintro k ⟨S, -, rfl, hreach⟩
  by_cases hS : S = Finset.univ
  · rw [hS, Finset.card_univ]
  · obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_iff_forall.2 h)
    have h1 : ∑ x ∈ S, q x + q y ≤ ∑ x, q x := by
      rw [add_comm, ← Finset.sum_insert hy]
      exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ (hq x).le
    have := hq y
    linarith

-- So the level `1` keeps the five answers of the second example at the temperatures `1` and `2`.
example : topPSize (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) 1 = 5 ∧
    topPSize (fun x ↦ (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x ^ (1 / 2 : ℝ))
      1 = 5 := by
  have hq : ∀ x : Fin 5, 0 < (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x :=
    fun x ↦ by fin_cases x <;> simp
  exact ⟨by simpa using topPSize_one hq,
    by simpa using topPSize_one fun x ↦ Real.rpow_pos_of_pos (hq x) (1 / 2 : ℝ)⟩

/-! ### One answer -/

-- With one answer, top-p keeps it for `0 < c ≤ 1`.
example (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) : topPSize (fun _ : Fin 1 ↦ (1 : ℝ)) c = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨Finset.univ, fun y _ z hz ↦ absurd (Finset.mem_univ z) hz,
    rfl, by simpa using hc1⟩) (le_csInf ⟨1, Finset.univ, fun y _ z hz ↦
      absurd (Finset.mem_univ z) hz, rfl, by simpa using hc1⟩ ?_)
  rintro k ⟨S, -, rfl, hreach⟩
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [Finset.card_eq_zero.1 h] at hreach
    simp at hreach
    linarith
  · exact h

-- For `c ≤ 0` the size is `0`.
example (c : ℝ) (hc : c ≤ 0) : topPSize (fun _ : Fin 1 ↦ (1 : ℝ)) c = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, fun y hy ↦ absurd hy (Finset.notMem_empty y), rfl,
    by simpa using hc⟩)

-- For `c = 2 > 1` no set has enough probability, and the size is `0` by convention.
example : topPSize (fun _ : Fin 1 ↦ (1 : ℝ)) 2 = 0 := by
  have h : {k | ∃ S : Finset (Fin 1), IsTopSet (fun _ ↦ (1 : ℝ)) S ∧ S.card = k ∧
      2 * ∑ _y : Fin 1, (1 : ℝ) ≤ ∑ _y ∈ S, (1 : ℝ)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨S, -, -, hreach⟩
    simp at hreach
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    omega
  simp only [topPSize]
  rw [h, Nat.sInf_empty]

/-! ### The two examples -/

-- At the level `9/10`, `1` answer at the temperature `1` and `88` at the temperature `2`.
example : topPSize (fun x : Fin 101 ↦ if x = 0 then (900 : ℝ) else 1) (9 / 10) = 1 ∧
    topPSize (fun x : Fin 101 ↦ (if x = 0 then (900 : ℝ) else 1) ^ (1 / 2 : ℝ)) (9 / 10) = 88 :=
  ⟨temperature_truncation_examples.1, temperature_truncation_examples.2.1⟩

-- At the level `3/4`, truncating before the temperature `2` keeps `2` answers and after it `3`,
-- in agreement with the comparison of the theorem.
example : topPSize (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) (3 / 4) ≤
    topPSize (fun x ↦ (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x ^ (1 / 2 : ℝ))
      (3 / 4) := by
  have hq : ∀ x : Fin 5, 0 < (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x :=
    fun x ↦ by fin_cases x <;> simp
  exact (topPSize_power_antitone hq (β' := 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (3 / 4)).2 (by norm_num)

/-! ### Min-p and top-k -/

-- The weights of the second example.
private noncomputable def q : Fin 5 → ℝ := ![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16]

-- The weights are nonnegative.
private theorem q_nonneg : ∀ x, 0 ≤ q x := fun x ↦ by fin_cases x <;> simp [q] <;> norm_num

-- Min-p with the threshold `1/2` after the temperature `2` keeps the second answer, since the
-- threshold `(1/2)² = 1/4` before the temperature gives `9/64 ≤ 4/16`.
example : 1 / 2 * powerLaw q (1 / 2) 0 ≤ powerLaw q (1 / 2) 1 := by
  rw [((topK_minP_commute q_nonneg (by norm_num : (0 : ℝ) < 1 / 2)).2 0 (1 / 2) (by norm_num) 1)]
  rw [show ((1 / 2 : ℝ)⁻¹) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simp [q]
  norm_num

-- The two most probable answers are the two most probable ones after the temperature `2`.
example : IsTopSet (powerLaw q (1 / 2)) {0, 1} := by
  rw [((topK_minP_commute q_nonneg (by norm_num : (0 : ℝ) < 1 / 2)).1 {0, 1}).1]
  intro y hy z hz
  fin_cases y <;> fin_cases z <;> simp_all [q] <;> norm_num

-- Restricting to these two answers commutes with the temperature `2`.
example : restrictLaw (powerLaw q (1 / 2)) {0, 1} = powerLaw (restrictLaw q {0, 1}) (1 / 2) :=
  ((topK_minP_commute q_nonneg (by norm_num : (0 : ℝ) < 1 / 2)).1 {0, 1}).2

end CSLibExtTest.MachineLearning.TemperatureAndTruncation
