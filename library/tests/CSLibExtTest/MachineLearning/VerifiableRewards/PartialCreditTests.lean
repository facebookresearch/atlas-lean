/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.PartialCredit

/-!
# Tests for partial credit

Three answers with uniform reference probabilities: answer `0` is right, answer `1` is wrong
with credit `1/2`, answer `2` is wrong with credit `0`. The penalty is `β = 1 / log 2`, so that
`e^{1/β} = 2` and `e^{(1/2)/β} = √2`.

* The all-or-nothing optimum has accuracy `1/2`; the partial-credit optimum has accuracy
  `2 / (3 + √2)`, which is smaller.
* The odds of the partial-credit optimum are at least `√2 / 2`, and its accuracy tends to `1` as
  the penalty tends to `0`.
* With full credit on answer `1`, the accuracy stays at most `1/2` for every penalty.
* At most the divergence of the all-or-nothing optimum, no law has accuracy above `1/2`.
-/

open Finset Real MeasureTheory InformationTheory Filter Topology
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.VerifiableRewards.PartialCredit

namespace CSLibExtTest.MachineLearning.VerifiableRewards.PartialCredit

/-- The uniform reference law on three answers. -/
noncomputable def ref : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => 3⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- The right answers. -/
def right : Finset (Fin 3) := {0}

/-- The partial credit: `1` for the right answer, `1/2` and `0` for the wrong ones. -/
noncomputable def credit : Fin 3 → ℝ := ![1, 1 / 2, 0]

/-- The penalty `1 / log 2`. -/
noncomputable def penalty : ℝ := 1 / Real.log 2

/-- The reference probabilities are `1/3`. -/
theorem ref_toReal (y : Fin 3) : (ref y).toReal = 1 / 3 := by
  simp [ref]

/-- The reference accuracy is `1/3`. -/
theorem accuracy_ref : (accuracy ref right : ℝ) = 1 / 3 := by
  change ∑ y ∈ right, (ref y).toReal = 1 / 3
  simp [right, ref_toReal]

/-- The penalty is positive. -/
theorem penalty_pos : 0 < penalty := by
  unfold penalty
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

/-- `e^{1/β} = 2`. -/
theorem exp_one_div_penalty : exp (1 / penalty) = 2 := by
  rw [penalty, one_div_one_div, exp_log (by norm_num)]

/-- `e^{(1/2)/β} = √2`. -/
theorem exp_half_div_penalty : exp (1 / 2 / penalty) = √2 := by
  rw [show 1 / 2 / penalty = Real.log 2 / 2 by rw [penalty]; field_simp,
    ← Real.log_sqrt (by norm_num), exp_log (by positivity)]

/-- The credit is `1` on the right answer. -/
theorem credit_right : ∀ y ∈ right, credit y = 1 := by
  intro y hy
  simp only [right, mem_singleton] at hy
  subst hy
  rfl

/-- The credit is nonnegative on the wrong answers. -/
theorem credit_nonneg : ∀ y ∉ right, 0 ≤ credit y := by
  intro y _
  fin_cases y <;> norm_num [credit]

/-- **The all-or-nothing optimum has accuracy `1/2`.** -/
theorem accuracy_allOrNothing :
    (accuracy (tilt ref (allOrNothing right) penalty) right : ℝ) = 1 / 2 := by
  rw [(accuracy_le_allOrNothing penalty_pos credit_right credit_nonneg).2.1, accuracy_ref,
    exp_one_div_penalty]
  norm_num

/-- **The partial-credit optimum has accuracy `2 / (3 + √2)`.** -/
theorem accuracy_credit : (accuracy (tilt ref credit penalty) right : ℝ) = 2 / (3 + √2) := by
  change ∑ y ∈ right, (tilt ref credit penalty y).toReal = 2 / (3 + √2)
  simp only [right, sum_singleton, tilt, optimalPolicy_toReal, partitionFunction,
    Fin.sum_univ_three, ref_toReal]
  simp only [credit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_div, exp_zero, exp_one_div_penalty,
    exp_half_div_penalty]
  have : (0 : ℝ) < √2 := by positivity
  field_simp
  ring

/-- **Partial credit lowers the accuracy.** The accuracy of the partial-credit optimum is strictly
below that of the all-or-nothing optimum, since the wrong answer `1` has credit and positive
reference probability. -/
theorem credit_lt_allOrNothing :
    (accuracy (tilt ref credit penalty) right : ℝ) <
      accuracy (tilt ref (allOrNothing right) penalty) right := by
  obtain ⟨hle, -, hiff⟩ := accuracy_le_allOrNothing penalty_pos credit_right credit_nonneg
  refine lt_of_le_of_ne hle fun heq => ?_
  have h := (hiff (by rw [accuracy_ref]; norm_num)).1 heq 1 (by simp [right])
    (by simp [ref])
  norm_num [credit] at h

/-- **The odds of the partial-credit optimum.** They are at least `√2 / 2`, the odds `1/2` of the
reference times `e^{(1 - 1/2)/β} = √2`. -/
theorem odds_credit :
    √2 / 2 ≤ (accuracy (tilt ref credit penalty) right : ℝ) /
      (1 - accuracy (tilt ref credit penalty) right) := by
  have h := (partial_credit_odds (π₀ := ref) penalty_pos.le credit_right).1 (1 / 2) (by
    intro y hy
    fin_cases y
    · simp [right] at hy
    · norm_num [credit]
    · norm_num [credit])
  rw [accuracy_ref, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, exp_half_div_penalty] at h
  refine le_of_eq_of_le ?_ h
  ring

/-- **The accuracy of the partial-credit optimum tends to `1` as the penalty tends to `0`.** -/
theorem credit_tendsto_one :
    Tendsto (fun β => (accuracy (tilt ref credit β) right : ℝ)) (𝓝[>] 0) (𝓝 1) :=
  accuracy_tendsto_one credit_right (by rw [accuracy_ref]; norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    (by
      intro y hy
      fin_cases y
      · simp [right] at hy
      · norm_num [credit]
      · norm_num [credit])

/-- A verifier that is fooled by answer `1`: full credit on answers `0` and `1`. -/
noncomputable def fooled : Fin 3 → ℝ := ![1, 1, 0]

/-- **A wrong answer with full credit caps the accuracy.** With full credit on the wrong answer
`1`, the accuracy of the optimum is at most `1/2` for every penalty `β ≥ 0`. -/
theorem fooled_accuracy_le {β : ℝ} (hβ : 0 ≤ β) :
    (accuracy (tilt ref fooled β) right : ℝ) ≤ 1 / 2 := by
  have h := (partial_credit_odds hβ (f := fooled) (C := right) (π₀ := ref) (by
    intro y hy
    simp only [right, mem_singleton] at hy
    subst hy
    rfl)).2 1 (by simp [right]) (by norm_num [fooled])
  rw [accuracy_ref, ref_toReal] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **At the same divergence, no law beats the all-or-nothing optimum.** Every law whose
divergence from the reference is at most that of the all-or-nothing optimum has accuracy at most
`1/2`. -/
theorem accuracy_le_half_of_klDiv_le (ν : PMF (Fin 3))
    (hν : klDiv ν.toMeasure ref.toMeasure ≤
      klDiv (tilt ref (allOrNothing right) penalty).toMeasure ref.toMeasure) :
    (accuracy ν right : ℝ) ≤ 1 / 2 := by
  have h := (accuracy_le_of_klDiv_le (π₀ := ref) (C := right) (β := penalty)).2.2 penalty_pos ν hν
  rwa [accuracy_allOrNothing] at h

end CSLibExtTest.MachineLearning.VerifiableRewards.PartialCredit
