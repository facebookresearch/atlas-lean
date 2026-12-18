/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import Mathlib.Tactic.NormNum

/-!
# Hedge tests

The reals are not computable, so the fixtures are checked by proof: with two experts and one
round of losses `0, 1`, Hedge pays `1/2` from unit weights, the experts end with weights `1`
and `exp (-η)`, and the round's second moment is `1/2`; the chord inequality is an equality at
`x = 0` and `x = 1`; a two-round run splits after its first round. Closed checks instantiate the
first- and second-order loss bounds, and the second-order bound with coefficient `η / 2`, also on
the one-round fixture, where it reads `1/2 ≤ η / 4 + log 2 / η`. The one-round bound with half the
second moment is an equality at the rate `0` and is checked on the one-round fixture.
-/

namespace Cslib.MachineLearning.Hedge

open Real

private noncomputable def round1 : Fin 2 → ℝ := ![0, 1]

example (η : ℝ) : algLoss η [round1] (fun _ => 1) = 1 / 2 := by
  simp only [algLoss, roundLoss, total, Fin.sum_univ_two, round1]
  norm_num

example (η : ℝ) : weights η [round1] (fun _ => 1) = ![1, exp (-η)] := by
  funext i
  rw [weights_apply]
  fin_cases i <;> simp [expertLoss, round1]

example (η : ℝ) : exp (-η * 0) = 1 - (1 - exp (-η)) * 0 := by simp

example (η : ℝ) : exp (-η * 1) = 1 - (1 - exp (-η)) * 1 := by simp

/-- The second moment of the same round is `1/2`, and a run splits at any round. -/
example (η : ℝ) : algSq η [round1] (fun _ => 1) = 1 / 2 := by
  simp only [algSq, roundSq, total, Fin.sum_univ_two, round1]
  norm_num

example (η : ℝ) : algLoss η ([round1] ++ [round1]) (fun _ => 1) =
    1 / 2 + algLoss η [round1] (weights η [round1] fun _ => 1) := by
  rw [algLoss_append]
  congr 1
  simp only [algLoss, roundLoss, total, Fin.sum_univ_two, round1]
  norm_num

/-! Closed checks -/

example (η : ℝ) (ls : List (Fin 5 → ℝ)) (hb : Bounded ls) (i : Fin 5) :
    (1 - exp (-η)) * algLoss η ls (fun _ => 1) ≤ η * expertLoss i ls + log 5 := by
  have := algLoss_le ls hb i (η := η)
  simpa using this

example (η : ℝ) (hη : 0 < η) (ls : List (Fin 5 → ℝ)) (hb : Nonneg ls) (i : Fin 5) :
    algLoss η ls (fun _ => 1) ≤ expertLoss i ls + η * algSq η ls (fun _ => 1) + log 5 / η := by
  have := algLoss_le_sq hη ls hb i
  simpa using this

example (η : ℝ) (hη : 0 < η) (ls : List (Fin 5 → ℝ)) (hb : Nonneg ls) (i : Fin 5) :
    algLoss η ls (fun _ => 1) ≤
      expertLoss i ls + η / 2 * algSq η ls (fun _ => 1) + log 5 / η := by
  have := algLoss_le_half_sq hη ls hb i
  simpa using this

/-- On the one-round fixture, with losses `0, 1`, the bound with coefficient `η / 2` for the expert
of loss `0` reads `1/2 ≤ η / 4 + log 2 / η`. -/
example (η : ℝ) (hη : 0 < η) : (1 : ℝ) / 2 ≤ η / 4 + log 2 / η := by
  have hb : Nonneg [round1] := by
    intro ℓ hℓ i
    simp only [List.mem_singleton] at hℓ
    subst hℓ
    fin_cases i <;> simp [round1]
  have h := algLoss_le_half_sq hη [round1] hb 0
  have hL : algLoss η [round1] (fun _ => 1) = 1 / 2 := by
    simp only [algLoss, roundLoss, total, Fin.sum_univ_two, round1]
    norm_num
  have hQ : algSq η [round1] (fun _ => 1) = 1 / 2 := by
    simp only [algSq, roundSq, total, Fin.sum_univ_two, round1]
    norm_num
  have hE : expertLoss 0 [round1] = 0 := by simp [expertLoss, round1]
  rw [hL, hQ, hE] at h
  norm_num at h ⊢
  linarith

#print axioms algLoss_le
#print axioms total_weights_le
#print axioms algLoss_le_sq
#print axioms algLoss_le_half_sq

/-- The one-round fixture has second moment `1/2 ≤ 1 = T`. -/
example (η : ℝ) : algSq η [round1] (fun _ => 1) ≤ [round1].length := by
  refine algSq_le_length (by norm_num) _ _ (fun _ => one_pos) ?_
  intro ℓ hℓ i
  simp only [List.mem_singleton] at hℓ
  subst hℓ
  fin_cases i <;> simp [round1]

example (ls : List (Fin 5 → ℝ)) (hb : Bounded ls) (hT : 0 < ls.length) (i : Fin 5) :
    algLoss (√(log 5 / ls.length)) ls (fun _ => 1) - expertLoss i ls ≤
      2 * √(ls.length * log 5) := by
  simpa using regret_le_two_sqrt ls hb hT (by norm_num) i

/-- At the rate `0` the round bound with half the second moment is an equality: the update keeps
the weights, and the right side is the total weight. -/
example (w ℓ : Fin 3 → ℝ) :
    total (update 0 w ℓ) = total w * exp (-0 * roundLoss w ℓ + 0 ^ 2 / 2 * roundSq w ℓ) := by
  simp [total, update]

example (w ℓ : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (hℓ : ∀ i, 0 ≤ ℓ i) :
    total (update 0 w ℓ) ≤ total w * exp (-0 * roundLoss w ℓ + 0 ^ 2 / 2 * roundSq w ℓ) :=
  total_update_le_half_sq hw (by norm_num) le_rfl hℓ

/-- On the one-round fixture from unit weights, where the round's loss and second moment are both
`1/2`, the round bound reads `1 + e^{-η} ≤ 2 exp (-η / 2 + η ^ 2 / 4)` for `η ≥ 0`. -/
example (η : ℝ) (hη : 0 ≤ η) : 1 + exp (-η) ≤ 2 * exp (-η / 2 + η ^ 2 / 4) := by
  have h := total_update_le_half_sq (w := fun _ : Fin 2 => (1 : ℝ)) (ℓ := round1)
    (fun _ => one_pos) (by norm_num) hη (fun i => by fin_cases i <;> simp [round1])
  simp only [total, update, roundLoss, roundSq, Fin.sum_univ_two, round1, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, exp_zero, one_mul, mul_one] at h
  convert h using 2
  · norm_num
  · congr 1
    ring

end Cslib.MachineLearning.Hedge
