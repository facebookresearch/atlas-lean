/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.AssignmentCoordinationFrictions

/-!
# Tests for the assignment economy with coordination frictions

In an economy with one worker type and one firm type, both of measure $1$ and with output $1$,
sending every worker to the firm type is a strategy inducing the queue $1$, the only feasible
queue is $1$, it is the social optimum, the output is $1 - e^{-1}$, and the queue together with
the shadow value $e^{-1}$ satisfies the complementary slackness conditions. In every economy the
application counts at a firm are independent Poisson counts; with queue $1$, a firm receives no
application with probability $e^{-1}$. The checks go through the module's public equations and
characterizations, with an ordinary import.
-/

open Real Domains.Economics.Labor.AssignmentCoordinationFrictions

namespace DomainsTest.Economics.Labor.AssignmentCoordinationFrictions

/-- One worker type and one firm type, both of measure $1$, producing $1$ when matched. -/
def single : AssignmentEconomy 1 1 where
  one_le_workerTypes := le_rfl
  one_le_firmTypes := le_rfl
  workerMeasure _ := 1
  firmMeasure _ := 1
  production _ _ := 1
  workerMeasure_pos _ := one_pos
  firmMeasure_pos _ := one_pos
  production_nonneg _ _ := zero_le_one
  production_mono_worker _ _ _ _ := le_rfl
  production_mono_firm _ _ _ _ := le_rfl

/-- With one worker type, no type is more productive than the only one. -/
theorem filter_lt_eq_empty : (Finset.univ.filter fun m' : Fin 1 => (0 : Fin 1) < m') = ∅ := by
  decide

/-- There is no more productive worker type than the only one, so its queue above is $0$. -/
example (q : Fin 1 → Fin 1 → ℝ) : AssignmentEconomy.queueAbove q 0 0 = 0 := by
  rw [AssignmentEconomy.queueAbove_def, filter_lt_eq_empty, Finset.sum_empty]

/-- Sending every worker to the only firm type is a strategy, and it induces the queue $1$. -/
example : AssignmentEconomy.IsStrategy (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) ∧
    single.strategyQueue (fun _ _ => 1) 0 0 = 1 :=
  ⟨(AssignmentEconomy.isStrategy_iff _).2 fun _ => ⟨fun _ => zero_le_one, by simp⟩,
    by simp [AssignmentEconomy.strategyQueue_def, single]⟩

/-- The application counts of the worker types at a firm are independent: a joint outcome has the
product of the Poisson probabilities of its counts. -/
example {M N : ℕ} (q : Fin M → Fin N → ℝ) (n : Fin N) (k : Fin M → ℕ) :
    AssignmentEconomy.applicationCountLaw q n {k} =
      ∏ m, ProbabilityTheory.poissonMeasure (q m n).toNNReal {k m} := by
  rw [AssignmentEconomy.applicationCountLaw_def]
  exact MeasureTheory.Measure.pi_singleton _ k

/-- With queue $1$, a firm receives no application with probability $e^{-1}$. -/
example : AssignmentEconomy.applicationCountLaw (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) 0
    {fun _ => 0} = ENNReal.ofReal (exp (-1)) := by
  rw [AssignmentEconomy.applicationCountLaw_def, MeasureTheory.Measure.pi_singleton]
  simp [ProbabilityTheory.poissonMeasure_singleton]

/-- With queue $1$ the output is $1 - e^{-1}$. -/
example : single.output (fun _ _ => 1) = 1 - exp (-1) := by
  have h (m n : Fin 1) : AssignmentEconomy.queueAbove (fun _ _ => (1 : ℝ)) m n = 0 := by
    rw [Subsingleton.elim m 0, AssignmentEconomy.queueAbove_def, filter_lt_eq_empty,
      Finset.sum_empty]
  simp [AssignmentEconomy.output_def, h, single]

/-- The only feasible queue is $1$. -/
example (q : Fin 1 → Fin 1 → ℝ) : single.IsFeasible q ↔ q 0 0 = 1 := by
  rw [AssignmentEconomy.isFeasible_iff]
  constructor
  · rintro ⟨-, h⟩
    simpa [single] using h 0
  · intro h
    refine ⟨fun m n => ?_, fun m => ?_⟩
    · rw [Subsingleton.elim m 0, Subsingleton.elim n 0, h]
      exact zero_le_one
    · simpa [single, Subsingleton.elim m 0] using h

/-- The queue $1$ is the social optimum. -/
example : single.IsSocialOptimum fun _ _ => 1 := by
  refine (AssignmentEconomy.isSocialOptimum_iff _ _).2
    ⟨(AssignmentEconomy.isFeasible_iff _ _).2 ⟨fun _ _ => zero_le_one, fun m => by simp [single]⟩,
      fun q' hq' => ?_⟩
  have h : q' = fun _ _ => 1 := by
    funext m n
    rw [Subsingleton.elim m 0, Subsingleton.elim n 0]
    simpa [single] using ((AssignmentEconomy.isFeasible_iff _ _).1 hq').2 0
  rw [h]

/-- The queue $1$ and the shadow value $e^{-1}$ satisfy the complementary slackness conditions. -/
example : single.ComplementarySlackness (fun _ _ => 1) fun _ => exp (-1) := by
  rw [AssignmentEconomy.complementarySlackness_iff]
  intro m n
  have hmp : single.marginalProduct (fun _ _ => 1) m n = exp (-1) := by
    rw [Subsingleton.elim m 0, Subsingleton.elim n 0]
    simp [AssignmentEconomy.marginalProduct_def, AssignmentEconomy.queueFrom_def, single]
  exact ⟨hmp.le, fun _ => hmp.symm⟩

end DomainsTest.Economics.Labor.AssignmentCoordinationFrictions
