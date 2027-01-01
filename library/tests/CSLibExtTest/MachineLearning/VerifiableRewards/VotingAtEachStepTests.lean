/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.VotingAtEachStep
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for voting at every step of a long task

Two steps with three attempts each, every attempt right with probability `3/4`, all independent:
the space is `Fin 2 → Fin 3 → Bool` with the product of Bernoulli laws.

* The two majorities are right with probability exactly `(27/32)²`.
* The bounds of voting at every step: at least `1 - 2 e^{-3/8}` and at most `(63/64)²`.
* The three attempts read as complete answers: one of them is right with probability at most
  `3 (3/4)²`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.VotingAtEachStep

open MeasureTheory ProbabilityTheory Finset unitInterval
open Cslib.MachineLearning.VerifiableRewards
open Cslib.Complexity.BPPAmplification (majority)

-- The probability `3/4` as a point of the unit interval.
private noncomputable def p34 : I := ⟨3 / 4, by norm_num, by norm_num⟩

-- The law of one attempt: right with probability `3/4`.
private noncomputable def ν : Measure Bool := bernoulliMeasure true false p34

-- The law of one attempt is a probability measure.
private instance : IsProbabilityMeasure ν := by unfold ν; infer_instance

-- The law of the six attempts.
private noncomputable def μ : Measure (Fin 2 → Fin 3 → Bool) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ ν

-- The law of the six attempts is a probability measure.
private instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

-- One attempt is right with probability `3/4`.
private theorem ν_true : ν.real {true} = 3 / 4 := by
  rw [ν, bernoulliMeasure_real_apply_of_mem_of_notMem p34 MeasurableSet.of_discrete rfl (by simp)]
  rfl

-- One attempt is wrong with probability `1/4`.
private theorem ν_false : ν.real {false} = 1 / 4 := by
  rw [ν, bernoulliMeasure_real_apply_of_notMem_of_mem p34 MeasurableSet.of_discrete (by simp) rfl]
  simp [p34]
  norm_num

-- The law of the attempt `i` of the step `k` is `ν`.
private theorem map_eval (k : Fin 2) (i : Fin 3) : μ.map (fun ω ↦ ω k i) = ν := by
  rw [show (fun ω : Fin 2 → Fin 3 → Bool ↦ ω k i) = (fun x ↦ x i) ∘ (fun ω ↦ ω k) from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k), μ,
    (measurePreserving_eval _ k).map_eq, (measurePreserving_eval _ i).map_eq]

-- The probability that the attempt `i` of the step `k` takes the value `b`.
private theorem real_eval (k : Fin 2) (i : Fin 3) (b : Bool) :
    μ.real {ω | ω k i = b} = ν.real {b} := by
  rw [← map_eval k i, map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]
  rfl

-- The steps are independent.
private theorem steps_indep : iIndepFun (fun k (ω : Fin 2 → Fin 3 → Bool) ↦ (ω k · )) μ :=
  iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable

-- The attempts of a step are independent.
private theorem attempts_indep (k : Fin 2) :
    iIndepFun (fun i (ω : Fin 2 → Fin 3 → Bool) ↦ ω k i) μ := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i (ω : Fin 2 → Fin 3 → Bool) ↦ ω k i)
    fun i ↦ ((measurable_pi_apply i).comp (measurable_pi_apply k)).aemeasurable]
  have h1 : μ.map (fun ω i ↦ ω k i) = Measure.pi fun _ ↦ ν := by
    rw [μ]; exact (measurePreserving_eval _ k).map_eq
  rw [h1]
  congr 1
  funext i
  exact (map_eval k i).symm

-- One attempt takes the value `b` with probability `3/4` if `b` is true and `1/4` otherwise.
private theorem ν_apply (b : Bool) : ν.real {b} = if b then 3 / 4 else 1 / 4 := by
  cases b
  · simpa using ν_false
  · simpa using ν_true

-- A sum over the vote vectors of `n + 1` attempts, split by the first attempt.
private theorem sum_fun_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ b : Bool, ∑ x : Fin n → Bool, f (Fin.cons b x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
  rfl

-- The majority of three attempts is right with probability `27/32`.
private theorem real_majority :
    (Measure.pi fun _ : Fin 3 ↦ ν).real {x | majority x = true} = 27 / 32 := by
  classical
  have hset : {x : Fin 3 → Bool | majority x = true} =
      ↑(Finset.univ.filter fun x : Fin 3 → Bool ↦ majority x = true) := by
    ext; simp
  have hsing : ∀ x : Fin 3 → Bool, (Measure.pi fun _ : Fin 3 ↦ ν).real {x} =
      ∏ i, ν.real {x i} := fun x ↦ by
    rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [hset, ← sum_measureReal_singleton, Finset.sum_filter]
  simp only [hsing, ν_apply]
  simp only [sum_fun_succ, Fintype.sum_bool, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_unique, Finset.prod_singleton]
  simp (config := { decide := true }) [majority]
  norm_num

/-- The two majorities are right with probability exactly `(27/32)²`. -/
example : μ.real {ω | ∀ k, majority (fun i ↦ ω k i) = true} = (27 / 32) ^ 2 := by
  have hset : {ω : Fin 2 → Fin 3 → Bool | ∀ k, majority (fun i ↦ ω k i) = true} =
      Set.univ.pi fun _ ↦ {x | majority x = true} := by
    ext; simp
  rw [hset, measureReal_def, μ, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, real_majority]
  norm_num

/-- Voting at every step, with `γ = 1/4`: the two majorities are right with probability at least
`1 - 2 e^{-3/8}`. -/
example : 1 - 2 * Real.exp (-(3 / 8)) ≤ μ.real {ω | ∀ k, majority (fun i ↦ ω k i) = true} := by
  have h := (voting_at_each_step_reliable μ (fun k i ω ↦ ω k i)
    (fun k i ↦ (measurable_pi_apply i).comp (measurable_pi_apply k)) attempts_indep
    (γ := 1 / 4) (by norm_num) (fun k i ↦ by rw [real_eval, ν_false]; norm_num)).1
  refine le_trans (le_of_eq ?_) h
  norm_num

/-- Voting at every step, with attempts right with probability `3/4`: the two majorities are right
with probability at most `(63/64)²`. -/
example : μ.real {ω | ∀ k, majority (fun i ↦ ω k i) = true} ≤ (63 / 64) ^ 2 := by
  have h := (voting_at_each_step_needs_log_votes μ (fun k i ω ↦ ω k i)
    (fun k i ↦ (measurable_pi_apply i).comp (measurable_pi_apply k)) steps_indep attempts_indep
    (p := 3 / 4) (by norm_num) (fun k i ↦ by rw [real_eval, ν_true])).1
  refine h.trans (le_of_eq ?_)
  norm_num

/-- The three attempts read as complete answers of two steps: one of them is right with probability
at most `3 (3/4)²`. -/
example : μ.real {ω | ∃ j : Fin 3, ∀ k, ω k j = true} ≤ 3 * (3 / 4) ^ 2 := by
  have hind : ∀ j : Fin 3, iIndepFun (fun k (ω : Fin 2 → Fin 3 → Bool) ↦ ω k j) μ := fun j ↦
    steps_indep.comp (fun _ x ↦ x j) fun _ ↦ measurable_pi_apply j
  have h := (complete_answers_right_le μ (fun j k ω ↦ ω k j) hind (p := 3 / 4)
    fun j k ↦ by rw [real_eval, ν_true]).1
  refine h.trans (le_of_eq ?_)
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.VotingAtEachStep
