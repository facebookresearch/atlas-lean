/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Measurement.CircularEvaluation
import Mathlib.Tactic

/-! # Tests for circular evaluation of multiple-choice questions

For a question with $4$ options whose right option is the option $2$:

* the rule that picks the position $0$ in every order is right in exactly one order and not in all
  of them;
* uniform guessing, independently in each order, passes with probability $1/256$;
* answers right with probability $9/10$ in each order, independently, have accuracy $9/10$ in each
  order and pass with probability $6561/10000$;
* a model that knows the answer with probability $1/2$ and otherwise guesses uniformly passes with
  probability $257/512$ and has accuracy $5/8$ in each order.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.Probability.Statistics.Measurement.CircularEvaluation

open _root_.MathlibExt.Probability.Statistics.Measurement.CircularEvaluation Finset

-- The rule that picks the position `0` in every order is right in exactly one order.
example : #{r : Fin 4 | (0 : Fin 4) + r = 2} = 1 ∧ ¬ ∀ r : Fin 4, (0 : Fin 4) + r = 2 :=
  ⟨(card_right_const_position 2 0).1, (card_right_const_position 2 0).2 (by norm_num)⟩

-- Uniform guessing on four positions passes with probability `1/256`.
example : circularScore (2 : Fin 4) (fun f => ∏ r, (fun _ => (1 / 4 : ℝ)) (f r)) = 1 / 256 := by
  rw [(circularScore_guess (2 : Fin 4) (fun _ => (1 / 4 : ℝ)) (fun _ => by norm_num)
    (by simp)).1]
  norm_num

-- The law that puts `9/10` on the right position and `1/30` on each other position.
private noncomputable def sharp (r p : Fin 4) : ℝ := if p = 2 - r then 9 / 10 else 1 / 30

private lemma sum_sharp (r : Fin 4) : ∑ p, sharp r p = 1 := by
  fin_cases r <;> simp [sharp, Fin.sum_univ_four] <;> norm_num

-- Answers right with probability `9/10` in each order: accuracy `9/10`, circular score `0.9⁴`.
example : (∀ r, accuracy (2 : Fin 4) (fun f => ∏ r', sharp r' (f r')) r = 9 / 10) ∧
    circularScore (2 : Fin 4) (fun f => ∏ r, sharp r (f r)) = 6561 / 10000 := by
  refine ⟨fun r => ?_, ?_⟩
  · rw [accuracy_pi 2 sharp sum_sharp r]
    simp [sharp]
  · rw [circularScore_pi]
    simp [sharp]
    norm_num

-- Knowing with probability `1/2` and otherwise guessing uniformly.
example : circularScore (2 : Fin 4) (knowOrGuess 2 (1 / 2) fun _ => 1 / 4) = 257 / 512 ∧
    ∀ r, accuracy (2 : Fin 4) (knowOrGuess 2 (1 / 2) fun _ => 1 / 4) r = 5 / 8 := by
  have h := knowOrGuess_spec (2 : Fin 4) (1 / 2) (fun _ => (1 / 4 : ℝ))
    (by simp)
  refine ⟨?_, fun r => ?_⟩
  · rw [h.1]
    norm_num
  · rw [h.2 r]
    norm_num

end MathlibExtTest.Probability.Statistics.Measurement.CircularEvaluation
