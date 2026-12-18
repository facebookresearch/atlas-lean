/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveRangeSimulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# An adaptive interaction with path-dependent loss

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 2.2, p. 41, asks for robustness of the random-choice model.
The tree and its exact probabilities below are diagnostics of the finite compiler used here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace AdaptiveRangeSimulationTest

open MathlibExt.Complexity.AdaptiveRangeSimulation Finset

/-- **A first reply determines both stopping time and the next range.** The first request has
three possibilities. Answer zero accepts immediately, answer one requests a binary value and
accepts zero, and answer two requests a ternary value and accepts two. Two fair bits per request
give $7/16$ acceptance rather than $11/18$; timeout has mass $1/4$ at the root and $1/16$ at
the specific prefix recording the first ternary answer two. Both timeout types reject.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 2.2, p. 41, does not specify a tree or time cap. These
path-sensitive probabilities are computed here for the bounded fair-bit simulation. -/
theorem adaptive_branch :
    let tree : Tree Bool 2 := .ask 2 fun i ↦ if i = 0 then .done true else if i = 1 then
      .ask 1 (fun j ↦ .done (decide (j = 0))) else .ask 2 (fun j ↦ .done (decide (j = 2)))
    let accept := fun z : Trace Bool ↦ if z.2 = some true then (1 : ℝ) else 0
    ideal tree accept = 11 / 18 ∧ mean (fun bits ↦ accept (run 2 tree bits)) = 7 / 16 ∧
      mean (fun bits ↦ if run 2 tree bits = ([],none) then (1 : ℝ) else 0) = 1 / 4 ∧
      mean (fun bits ↦ if run 2 tree bits = ([(3,2)],none) then (1 : ℝ) else 0) = 1 / 16 := by
  intro tree accept
  let Tape := Fin 2 → Fin 2 → Bool
  have score (P : Tape → Prop) [DecidablePred P] :
      mean (fun bits ↦ if P bits then (1 : ℝ) else 0) = ↑(univ.filter P).card / 16 := by
    simp [mean, Tape]
  have ha : #{bits : Tape | (run 2 tree bits).2 = some true} = 7 := by dsimp [tree]; decide +kernel
  have hr : #{bits : Tape | run 2 tree bits = ([], none)} = 4 := by dsimp [tree]; decide +kernel
  have hc : #{bits : Tape | run 2 tree bits = ([(3,2)], none)} = 1 := by
    dsimp [tree]; decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [tree, ideal, accept, mean, Fin.sum_univ_succ]
  · dsimp only [accept]; rw [score, ha]; norm_num
  · rw [score, hr]; norm_num
  · rw [score, hc]; norm_num

end AdaptiveRangeSimulationTest
