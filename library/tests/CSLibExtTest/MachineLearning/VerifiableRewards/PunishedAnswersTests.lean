/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.PunishedAnswers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for punished answers

* Two answers: after a punishment the punished answer loses and the other one gains, for all
  logits and every positive step.
* Three equally likely answers: the two unpunished answers stay equally likely.
* The example `(3/4, 1/8, 1/8)` with the second answer punished: the probabilities become
  `49152, 1, 256` over `49409`; the right third answer satisfies the condition of the one-step
  decrease; punishing the second answer again and again sends the favourite to `1` and the right
  answer to `0`.

Every hypothesis of the statements is proved.
-/

open Finset Filter Topology Cslib.MachineLearning.PunishedAnswers

namespace CSLibExtTest.MachineLearning.PunishedAnswers

/-- **Two answers.** Punishing the first answer lowers it and raises the second one. -/
theorem two_answers (z : Fin 2 → ℝ) {s : ℝ} (hs : 0 < s) :
    Real.softmax (punish z 0 s) 0 < Real.softmax z 0 ∧
      Real.softmax z 1 < Real.softmax (punish z 0 s) 1 := by
  obtain ⟨-, -, hy, -, hmax⟩ := punish_step z 0 s
  refine ⟨hy hs ⟨1, by decide⟩, hmax hs 1 (by decide) fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · exact le_rfl

/-- **Equally likely answers.** With equal logits, the two unpunished answers stay equally
likely. -/
theorem equal_answers (s : ℝ) :
    Real.softmax (punish (fun _ : Fin 3 => 0) 0 s) 1 =
      Real.softmax (punish (fun _ : Fin 3 => 0) 0 s) 2 := by
  obtain ⟨-, hratio, -⟩ := punish_step (fun _ : Fin 3 => 0) 0 s
  have h := hratio 1 2 (by decide) (by decide)
  have h1 : Real.softmax (fun _ : Fin 3 => (0 : ℝ)) 1 = Real.softmax (fun _ : Fin 3 => 0) 2 := by
    simp [Real.softmax]
  have hpos := Real.softmax_pos (fun _ : Fin 3 => (0 : ℝ)) 1
  rw [h1, sub_self, mul_zero, Real.exp_zero, mul_one] at h
  rw [← h1] at h
  exact (mul_right_cancel₀ hpos.ne' h).symm

/-- The logits of the example, the logarithms of `(3/4, 1/8, 1/8)`. -/
noncomputable def exampleLogits : Fin 3 → ℝ := fun i => Real.log (![3 / 4, 1 / 8, 1 / 8] i)

/-- The softmax of the logits of the example is `(3/4, 1/8, 1/8)`. -/
theorem softmax_exampleLogits : Real.softmax exampleLogits = ![3 / 4, 1 / 8, 1 / 8] := by
  funext i
  have hpos : ∀ j : Fin 3, (0 : ℝ) < ![3 / 4, 1 / 8, 1 / 8] j := fun j => by
    fin_cases j <;> norm_num
  simp only [exampleLogits, Real.softmax, Real.exp_log (hpos _)]
  rw [show ∑ j : Fin 3, (![3 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) j = 1 by
    simp [Fin.sum_univ_three]; norm_num, div_one]

/-- **The example.** Punishing the second answer with `s = 8 log 2` gives the probabilities
`49152, 1, 256` over `49409`, and the right third answer, which satisfies
`π(2) + π(1) ≤ ∑ π²`, loses for every positive step. -/
theorem example_step :
    Real.softmax (punish exampleLogits 1 (8 * Real.log 2)) =
        ![49152 / 49409, 1 / 49409, 256 / 49409] ∧
      ∀ s : ℝ, 0 < s → Real.softmax (punish exampleLogits 1 s) 2 < 1 / 8 := by
  refine ⟨(three_answers).1, fun s hs => ?_⟩
  obtain ⟨-, -, -, hdec, -⟩ := punish_step exampleLogits 1 s
  have h := hdec hs 2 (by decide) (by
    rw [softmax_exampleLogits]
    simp [Fin.sum_univ_three]
    norm_num)
  rw [softmax_exampleLogits] at h
  simpa using h

/-- **Punishing the second answer for ever.** In the example, the favourite tends to `1` and the
right third answer to `0`. -/
theorem example_forever {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℕ => Real.softmax ((fun w => punish w 1 s)^[t] exampleLogits) 0) atTop
        (𝓝 1) ∧
      Tendsto (fun t : ℕ => Real.softmax ((fun w => punish w 1 s)^[t] exampleLogits) 2) atTop
        (𝓝 0) := by
  obtain ⟨-, -, h0, hi⟩ := punish_forever exampleLogits (y := 1) (b := 0) (by decide) hs
    fun i hi hib => by
      rw [softmax_exampleLogits]
      fin_cases i
      · exact absurd rfl hib
      · exact absurd rfl hi
      · norm_num
  exact ⟨h0, hi 2 (by decide)⟩

end CSLibExtTest.MachineLearning.PunishedAnswers
