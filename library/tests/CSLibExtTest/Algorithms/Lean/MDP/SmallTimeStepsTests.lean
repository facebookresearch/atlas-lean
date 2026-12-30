/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SmallTimeSteps
import Mathlib.Tactic

/-!
# Decisions at small time steps: tests

Two states and two actions, with the discount rate `ρ = 1`. In state `0`, action `0` gives the
reward `1` per unit of time and jumps to state `1` at rate `1`; action `1` gives `0` and does not
jump. State `1` gives `0` and does not jump. The value is `(1/2, 0)` for the steps `h = 1/4` and
`h = 1/8`, and the action values in state `0` are `1/2` and `1/2 - h/2`: their gap is `h/2`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SmallTimeStepsTests

open ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision.SmallTimeSteps

-- The reward per unit of time.
private def r : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 0 then 1 else 0

-- The jump rates: from state `0` to state `1` at rate `1` under action `0`, no other jump.
private def G : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a s' ↦
  if s = 0 ∧ a = 0 then (if s' = 1 then 1 else -1) else 0

private theorem hG : ∀ a, IsRateMatrix (Matrix.of fun s s' ↦ G s a s') := fun a ↦
  ⟨fun i j hij ↦ by fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all [G],
    fun i ↦ by fin_cases a <;> fin_cases i <;> simp [G, Fin.sum_univ_two]⟩

private theorem adm (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 2) : IsAdmissible G 1 h :=
  ⟨hG, one_pos, h0, by linarith, fun s a ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [G] <;> linarith⟩

-- The largest of two numbers indexed by `Fin 2`.
private theorem sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by fin_cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

-- The value `(1/2, 0)` solves the equation of the optimal value.
private theorem solves : ∀ s, 1 * (![1 / 2, 0] : Fin 2 → ℝ) s =
    Finset.univ.sup' Finset.univ_nonempty fun a ↦
      r s a + ∑ s', G s a s' * (![1 / 2, 0] : Fin 2 → ℝ) s' := fun s ↦ by
  rw [sup'_fin_two]
  fin_cases s <;> norm_num [r, G, Fin.sum_univ_two]

-- The optimal value is `(1/2, 0)` at every admissible step.
private theorem value (h : ℝ) (hh : IsAdmissible G 1 h) : stepValue r hh = ![1 / 2, 0] :=
  (((stepValue_eq_iff r hG one_pos).2.1 h hh _).2 solves).symm

-- The action values in state `0` at an admissible step `h`.
private theorem qvalues (h : ℝ) (hh : IsAdmissible G 1 h) :
    stepQ r hh (0, 0) = 1 / 2 ∧ stepQ r hh (0, 1) = 1 / 2 - h / 2 := by
  have e := fun a ↦ (stepQ_eq r hh 0 a).1
  rw [value h hh] at e
  refine ⟨?_, ?_⟩
  · rw [e 0]; norm_num [advantageRate, r, G, Fin.sum_univ_two]
  · rw [e 1]; norm_num [advantageRate, r, G, Fin.sum_univ_two]; ring

example : stepValue r (adm (1 / 4) (by norm_num) (by norm_num)) = ![1 / 2, 0] ∧
    stepQ r (adm (1 / 4) (by norm_num) (by norm_num)) (0, 0) = 1 / 2 ∧
    stepQ r (adm (1 / 4) (by norm_num) (by norm_num)) (0, 1) = 3 / 8 := by
  obtain ⟨h1, h2⟩ := qvalues _ (adm (1 / 4) (by norm_num) (by norm_num))
  refine ⟨value _ _, h1, ?_⟩
  rw [h2]
  norm_num

example : stepValue r (adm (1 / 8) (by norm_num) (by norm_num)) = ![1 / 2, 0] ∧
    stepQ r (adm (1 / 8) (by norm_num) (by norm_num)) (0, 0) = 1 / 2 ∧
    stepQ r (adm (1 / 8) (by norm_num) (by norm_num)) (0, 1) = 7 / 16 := by
  obtain ⟨h1, h2⟩ := qvalues _ (adm (1 / 8) (by norm_num) (by norm_num))
  refine ⟨value _ _, h1, ?_⟩
  rw [h2]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.SmallTimeStepsTests
