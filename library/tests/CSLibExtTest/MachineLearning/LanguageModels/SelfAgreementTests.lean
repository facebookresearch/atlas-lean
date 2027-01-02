/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LanguageModels.SelfAgreement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open Cslib.MachineLearning.LanguageModels.SelfAgreement

namespace CSLibExtTest.MachineLearning.LanguageModels.SelfAgreement

-- One question of weight `1`.
def oneQ : Unit → ℝ := fun _ ↦ 1

theorem oneQ_nonneg : ∀ x, 0 ≤ oneQ x := fun _ ↦ zero_le_one

theorem oneQ_sum : ∑ x, oneQ x = 1 := by simp [oneQ]

/-! ## One possible answer: the model is always right -/

-- With one possible answer (`K = 1`) the accuracy of any answer law summing to `1` is `1`.
example (p : Unit → Unit → ℝ) (hp : ∀ x, ∑ y, p x y = 1) :
    accuracy oneQ p (fun _ ↦ ()) = 1 := by
  have h := ((accuracy_sq_le_agreement oneQ_nonneg oneQ_sum p (fun _ ↦ ())).2.1 1
    (by simp) hp).1
  norm_num at h
  nlinarith [sq_nonneg (accuracy oneQ p (fun _ ↦ ()) - 1)]

/-! ## Two answers, right with probability `3/4` -/

-- The model: `true`, the right answer, with probability `3/4`.
noncomputable def twoAns : Unit → Bool → ℝ := fun _ y ↦ if y then 3 / 4 else 1 / 4

theorem accuracy_twoAns : accuracy oneQ twoAns (fun _ ↦ true) = 3 / 4 := by
  simp [accuracy, oneQ, twoAns]

theorem agreement_twoAns : agreement oneQ twoAns twoAns = 5 / 8 := by
  simp [agreement, oneQ, twoAns]
  norm_num

-- `A² = 9/16 ≤ 5/8 = G`.
example : accuracy oneQ twoAns (fun _ ↦ true) ^ 2 ≤ agreement oneQ twoAns twoAns :=
  (accuracy_sq_le_agreement oneQ_nonneg oneQ_sum twoAns _).1

-- For two answers the bound `|2A - 1| ≤ √(2G - 1)` holds, here with equality: `1/2 = √(1/4)`.
example : |2 * accuracy oneQ twoAns (fun _ ↦ true) - 1| ≤
    √(2 * agreement oneQ twoAns twoAns - 1) := by
  have h := ((accuracy_sq_le_agreement oneQ_nonneg oneQ_sum twoAns (fun _ ↦ true)).2.1 2
    (by simp) (fun _ ↦ by simp [twoAns]; norm_num)).1
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by push_cast at h; linarith)

example : √(2 * agreement oneQ twoAns twoAns - 1) =
    |2 * accuracy oneQ twoAns (fun _ ↦ true) - 1| := by
  rw [agreement_twoAns, accuracy_twoAns]
  rw [show (2 : ℝ) * (5 / 8) - 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [abs_of_pos]

-- With two answers, self-agreement `5/8` puts the accuracy between `1/4` and `3/4`.
example (p : Unit → Bool → ℝ) (hp : ∀ x, ∑ y, p x y = 1) (c : Unit → Bool)
    (hG : agreement oneQ p p = 5 / 8) : 1 / 4 ≤ accuracy oneQ p c ∧ accuracy oneQ p c ≤ 3 / 4 := by
  have h := ((accuracy_sq_le_agreement oneQ_nonneg oneQ_sum p c).2.1 2 (by simp) hp).2
  have hs : √(((2 : ℕ) - 1 : ℝ) * ((2 : ℕ) * agreement oneQ p p - 1)) = 1 / 2 := by
    rw [hG, show ((2 : ℕ) - 1 : ℝ) * ((2 : ℕ) * (5 / 8) - 1) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  constructor <;> [refine le_trans ?_ h.1; refine h.2.trans ?_] <;> norm_num

-- The lower bound is attained by a model whose right answer has probability `1/4`.
example : ∃ (q : Unit → Fin 2 → ℝ) (d : Unit → Fin 2), (∀ x y, 0 ≤ q x y) ∧
    (∀ x, ∑ y, q x y = 1) ∧ accuracy (fun _ ↦ 1) q d = 1 / 4 ∧
    (1 : ℝ) / 4 =
      (1 - √(((2 : ℕ) - 1 : ℝ) * ((2 : ℕ) * agreement (fun _ ↦ 1) q q - 1))) / (2 : ℕ) :=
  (accuracy_sq_le_agreement oneQ_nonneg oneQ_sum twoAns (fun _ ↦ true)).2.2.2 2 le_rfl
    (1 / 4) (by norm_num) (by norm_num)

/-! ## Three answers: the bound is attained -/

-- The model: the right answer `0` with probability `1/2`, the two others `1/4` each.
noncomputable def threeAns : Unit → Fin 3 → ℝ := fun _ y ↦ if y = 0 then 1 / 2 else 1 / 4

theorem accuracy_threeAns : accuracy oneQ threeAns (fun _ ↦ 0) = 1 / 2 := by
  simp [accuracy, oneQ, threeAns]

theorem agreement_threeAns : agreement oneQ threeAns threeAns = 3 / 8 := by
  simp [agreement, oneQ, threeAns, Fin.sum_univ_three]
  norm_num

-- The accuracy equals the bound `(1 + √((K - 1)(K G - 1)))/K = (1 + √(1/4))/3 = 1/2`.
example : accuracy oneQ threeAns (fun _ ↦ 0) =
    (1 + √(((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) * agreement oneQ threeAns threeAns - 1))) / (3 : ℕ) := by
  rw [accuracy_threeAns, agreement_threeAns]
  rw [show ((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) * (3 / 8) - 1) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

-- The general attained case also gives a model with `K = 3` and accuracy `1/2`.
example : ∃ (q : Unit → Fin 3 → ℝ) (d : Unit → Fin 3), (∀ x y, 0 ≤ q x y) ∧
    (∀ x, ∑ y, q x y = 1) ∧ accuracy (fun _ ↦ 1) q d = 1 / 2 ∧
    (1 : ℝ) / 2 =
      (1 + √(((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) * agreement (fun _ ↦ 1) q q - 1))) / (3 : ℕ) :=
  (accuracy_sq_le_agreement oneQ_nonneg oneQ_sum twoAns (fun _ ↦ true)).2.2.1 3 (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)

/-! ## A model that contradicts itself on 40% of the questions -/

-- With self-agreement `3/5` the accuracy is below `78%`.
example {X Y : Type*} [Fintype X] [Fintype Y] (ω : X → ℝ) (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (p : X → Y → ℝ) (c : X → Y) (hG : agreement ω p p = 3 / 5) :
    accuracy ω p c < 78 / 100 := by
  have h := (accuracy_sq_le_agreement hω hω1 p c).1
  rw [hG] at h
  nlinarith [sq_nonneg (accuracy ω p c + 78 / 100)]

/-! ## No floor -/

-- The model with three answers has a counterpart with the same self-agreement `3/8` and
-- accuracy `0`.
example : ∃ p' : Unit → Option (Fin 3) → ℝ, agreement oneQ p' p' = 3 / 8 ∧
    accuracy oneQ p' (fun _ ↦ none) = 0 := by
  obtain ⟨p', -, -, hG, hA⟩ := exists_agreement_eq_and_accuracy_eq_zero oneQ threeAns
  exact ⟨p', hG.trans agreement_threeAns, hA⟩

/-! ## Two models -/

-- Always right and always wrong: disjoint answers, `G' = 0` and `A + A' = 1 = 1 + G'`.
noncomputable def alwaysTrue : Unit → Bool → ℝ := fun _ y ↦ if y then 1 else 0
noncomputable def alwaysFalse : Unit → Bool → ℝ := fun _ y ↦ if y then 0 else 1

example : agreement oneQ alwaysTrue alwaysFalse = 0 ∧
    accuracy oneQ alwaysTrue (fun _ ↦ true) + accuracy oneQ alwaysFalse (fun _ ↦ true) = 1 := by
  simp [agreement, accuracy, oneQ, alwaysTrue, alwaysFalse]

example : accuracy oneQ alwaysTrue (fun _ ↦ true) + accuracy oneQ alwaysFalse (fun _ ↦ true) ≤
    1 + agreement oneQ alwaysTrue alwaysFalse :=
  (accuracy_add_accuracy_le_one_add_agreement oneQ_nonneg _).1 oneQ_sum _ _
    (fun _ y ↦ by cases y <;> simp [alwaysTrue]) (fun _ y ↦ by cases y <;> simp [alwaysFalse])
    (fun _ ↦ by simp [alwaysTrue]) (fun _ ↦ by simp [alwaysFalse])

-- Three models that always give three different answers: each pair disagrees, the error rates
-- are `0, 1, 1`, and `6 ≤ 2 · 2 · 2`.
noncomputable def constModel (i : Fin 3) : Unit → Fin 3 → ℝ := fun _ y ↦ if y = i then 1 else 0

example : ∑ i, ∑ j ∈ univ.erase i, (1 - agreement oneQ (constModel i) (constModel j)) ≤
    2 * ((3 : ℕ) - 1 : ℝ) * ∑ i, (1 - accuracy oneQ (constModel i) (fun _ ↦ 0)) :=
  (accuracy_add_accuracy_le_one_add_agreement oneQ_nonneg _).2.2 oneQ_sum 3 constModel
    (fun i _ y ↦ by unfold constModel; split_ifs <;> norm_num)
    (fun i _ ↦ by simp [constModel])

/-! ## Counting only the answers of positive probability is not enough -/

-- With three answers of which only the two wrong ones have positive probability, the bound for
-- `K = 2` fails: `(2 · 0 - 1)² = 1 > 0 = (2 - 1)(2 · 1/2 - 1)`.
noncomputable def wrongPair : Unit → Fin 3 → ℝ := fun _ y ↦ if y = 0 then 0 else 1 / 2

example : ¬ (((2 : ℕ) : ℝ) * accuracy oneQ wrongPair (fun _ ↦ 0) - 1) ^ 2 ≤
    (((2 : ℕ) : ℝ) - 1) * ((2 : ℕ) * agreement oneQ wrongPair wrongPair - 1) := by
  simp [accuracy, agreement, oneQ, wrongPair, Fin.sum_univ_three]
  norm_num

end CSLibExtTest.MachineLearning.LanguageModels.SelfAgreement
