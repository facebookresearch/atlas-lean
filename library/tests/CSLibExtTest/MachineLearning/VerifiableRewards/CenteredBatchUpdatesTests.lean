/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.CenteredBatchUpdates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for centered batch updates

Two answers: `0` is right and `1` is wrong, the logits start at `0`, the batches have two
answers and the step size is `1`.

* The success rate is `1/2` and the failure odds are `1`; the batch with one right and one wrong
  answer moves the logits to `1/4` and `-1/4` and strictly raises the success rate.
* The group-relative factor with `ε = 1/2` is at least `1` on batches of both kinds and satisfies
  the condition of the lower bound.
* The five theorems with the plain baseline `m = 1`, and the upper bound with the group-relative
  factor, with every hypothesis proved.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.CenteredBatchUpdatesTests

open Finset Real Cslib.MachineLearning.VerifiableRewards.CenteredBatchUpdates
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleMean_eq_sum_div)

-- The answer `0` is right and the answer `1` is wrong.
private def R : Finset (Fin 2) := {0}

private lemma R_nonempty : R.Nonempty := ⟨0, by simp [R]⟩

private lemma successRate_zero : successRate R (0 : Fin 2 → ℝ) = 1 / 2 := by
  simp [successRate, R, softmax]

private lemma failureOdds_zero : failureOdds R (0 : Fin 2 → ℝ) = 1 := by
  rw [failureOdds, successRate_zero]; norm_num

-- The batch with one right and one wrong answer.
example :
    pgStep 1 (0 : Fin 2 → ℝ) ![0, 1] (fun i => 1 * centered R ![0, 1] i) = ![1 / 4, -1 / 4] := by
  funext y
  fin_cases y <;>
    simp only [pgStep, centered, sampleMean_eq_sum_div, Fin.sum_univ_two, Fintype.card_fin,
      reward, R, softmax] <;>
    norm_num

example : successRate R (0 : Fin 2 → ℝ) <
    successRate R (pgStep 1 (0 : Fin 2 → ℝ) ![0, 1] fun i => 1 * centered R ![0, 1] i) :=
  (centered_step (R := R) 0 ![0, 1] 1 1 0).2.2.2.1 one_pos one_pos ⟨0, by simp [R]⟩
    ⟨1, by simp [R]⟩

-- The group-relative factor with `ε = 1/2`.
private noncomputable def grpo (b : Fin 2 → Fin 2) : ℝ :=
  (√(sampleVar (fun j => reward R (b j)) + 1 / 2))⁻¹

private lemma grpo_nonneg (b : Fin 2 → Fin 2) : 0 ≤ grpo b := inv_nonneg.2 (Real.sqrt_nonneg _)

private lemma grpo_ge (b : Fin 2 → Fin 2) (h1 : ∃ i, b i ∈ R) (h2 : ∃ i, b i ∉ R) :
    1 ≤ grpo b :=
  (centered_step (R := R) 0 b 1 1 (1 / 2)).2.2.2.2.2.1 (by norm_num) (by norm_num) h1 h2

private lemma grpo_lower (b : Fin 2 → Fin 2) :
    grpo b * ((sampleMean fun j => reward R (b j)) * (1 - sampleMean fun j => reward R (b j))) ≤
      1 / 2 :=
  (centered_step (R := R) 0 b 1 1 (1 / 2)).2.2.2.2.2.2 (by norm_num)

-- The plain baseline satisfies the condition of the lower bound.
private lemma plain_lower (b : Fin 2 → Fin 2) :
    (fun _ : Fin 2 → Fin 2 => (1 : ℝ)) b *
      ((sampleMean fun j => reward R (b j)) * (1 - sampleMean fun j => reward R (b j))) ≤
        1 / 2 := by
  nlinarith [sq_nonneg ((sampleMean fun j => reward R (b j)) - 1 / 2)]

-- Own answers: the expected failure odds are at most `1 / (1 + (1 - e^{-1/4}) T / 4)`.
example (T : ℕ) :
    expectAfter (n := 2) policyWeight (centeredStep R 1 fun _ => 1) (failureOdds R) T 0 ≤
      1 / (1 + (1 - exp (-(1 / 4))) / 4 * T) := by
  have h := (own_answers_upper (le_refl 2) R_nonempty (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl) zero_le_one (0 : Fin 2 → ℝ) T).1
  rw [failureOdds_zero, successRate_zero] at h
  norm_num [R] at h
  refine h.trans (le_of_eq ?_)
  ring

-- The same with the group-relative factor.
example (T : ℕ) : expectAfter (n := 2) policyWeight (centeredStep R 1 grpo) (failureOdds R) T 0 ≤
    1 / (1 + (1 - exp (-(1 / 4))) / 4 * T) := by
  have h := (own_answers_upper (le_refl 2) R_nonempty grpo grpo_nonneg grpo_ge zero_le_one
    (0 : Fin 2 → ℝ) T).1
  rw [failureOdds_zero, successRate_zero] at h
  norm_num [R] at h
  refine h.trans (le_of_eq ?_)
  ring

-- Own answers: the expected failure odds are at least `1 / (1 + 2 (e - 1) T)`.
example (T : ℕ) : 1 / (1 + 2 * (exp 1 - 1) * T) ≤
    expectAfter (n := 2) policyWeight (centeredStep R 1 fun _ => 1) (failureOdds R) T 0 := by
  have h := own_answers_lower (R := R) (fun _ => 1) plain_lower zero_le_one (0 : Fin 2 → ℝ) T
  rw [failureOdds_zero] at h
  norm_num at h
  rw [one_div]
  exact h

-- A fixed law: uniform answers, and the right answer `0`.
private noncomputable def uniform : Fin 2 → ℝ := fun _ => 1 / 2

example (T : ℕ) :
    expectAfter (n := 2) (fun _ b => ∏ i, uniform (b i)) (centeredStep R 1 fun _ => 1)
      (failureOdds R) T 0 ≤
    (1 - successRate R 0) / softmax (0 : Fin 2 → ℝ) 0 *
      (1 - (∑ b : Fin 2 → Fin 2, (∏ i, uniform (b i)) *
        (if (∃ i, b i = 0) ∧ ∃ i, b i ∉ R then 1 else 0)) *
          (1 - exp (-(1 / ((2 : ℕ) : ℝ) ^ 2)))) ^ T :=
  stored_answers_upper uniform (fun _ => by norm_num [uniform])
    (by simp [uniform])
    (by simp [R] : (0 : Fin 2) ∈ R) (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    zero_le_one 0 T

-- One stored wrong answer: the expected failure odds are at most `(1 - (1 - e^{-1/4}) / 2)^T`.
example (T : ℕ) :
    expectAfter (n := 2) (storedFailureWeight 1) (centeredStep R 1 fun _ => 1) (failureOdds R) T 0 ≤
      (1 - (1 - exp (-(1 / 4))) / 2) ^ T := by
  have h := stored_failure_upper (le_refl 2) R_nonempty (by simp [R] : (1 : Fin 2) ∉ R)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl) zero_le_one (0 : Fin 2 → ℝ) T
  rw [failureOdds_zero, successRate_zero] at h
  norm_num [R] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

end Cslib.MachineLearning.VerifiableRewards.CenteredBatchUpdatesTests
