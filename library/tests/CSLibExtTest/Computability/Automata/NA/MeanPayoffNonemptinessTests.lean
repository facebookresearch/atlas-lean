/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.MeanPayoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quantitative nonemptiness tests

These tests are about the threshold problem that
`WantedExt.TheoryOfComputation.MeanPayoffNonemptinessWanted` states decidable (no library may import
`WantedExt`, so they use the model of `CSLibExt.Computability.Automata.NA.MeanPayoff`).

* Over an empty alphabet, for every automaton, mode and threshold, no word reaches the threshold.
* For the nondeterministic automaton `choice`, with states `0` and `1` and one letter, whose run
  that stays in `0` has weights `0` and whose run that moves to `1` has weights `2`, the threshold
  `2` is reached for both modes.
* For an automaton whose only run has weight `-1` at every step, the threshold `0` is not reached.
-/

namespace CSLibExtTest.Automata.MeanPayoffNonemptiness

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator (cesaroMean)
open Cslib.Automata.MeanPayoff

/-- Over an empty alphabet no word reaches any threshold, for every automaton and mode. -/
example (q : ℕ) (A : Automaton q 0) (mode : Mode) (ν : ℚ) :
    ¬ (A.language mode).ThresholdNonemptyAtLeast ν := by
  rintro ⟨w, -⟩
  exact (w 0).elim0

-- The mean of a constant sequence is that constant.
private theorem cesaroMean_const (v : ℝ) (n : ℕ) : cesaroMean (fun _ ↦ v) n = v := by
  unfold cesaroMean
  apply (div_eq_iff (by positivity : ((n : ℝ) + 1) ≠ 0)).2
  simp [mul_comm]

-- Both modes give a constant sequence its constant value.
private theorem eval_const (m : Mode) (v : ℝ) : m.eval (fun _ ↦ v) = (v : EReal) := by
  cases m <;> simp [Mode.eval, cesaroMean_const]

/-- States `0` and `1`, one letter: the edges `0 → 0` with weight `0`, `0 → 1` with weight `2` and
`1 → 1` with weight `2`. -/
def choice : Automaton 1 1 where
  initial := 0
  weight s _ t := if s = 0 then (if t = 0 then some 0 else some 2) else
    (if t = 1 then some 2 else none)
  total s _ := ⟨1, by fin_cases s <;> rfl⟩

/-- The only word over the one-letter alphabet. -/
def onlyWord : ℕ → Fin 1 := fun _ ↦ 0

/-- The run of `choice` that moves to state `1` at once and stays there. -/
def toOne : choice.Run onlyWord :=
  ⟨fun i ↦ if i = 0 then 0 else 1,
    ⟨rfl, fun i ↦ by by_cases hi : i = 0 <;> simp [Automaton.toNA, choice, hi]⟩⟩

/-- For both modes, the threshold `2` is reached by `choice`. -/
example (m : Mode) : (choice.language m).ThresholdNonemptyAtLeast 2 := by
  refine ⟨onlyWord, ?_⟩
  have hw : toOne.weights = fun _ ↦ (2 : ℝ) := by
    funext i
    by_cases hi : i = 0 <;> simp [Automaton.Run.weights, toOne, choice, hi]
  have hle : ((2 : ℝ) : EReal) ≤ choice.score m onlyWord := by
    have h := le_iSup (fun r : choice.Run onlyWord ↦ m.eval r.weights) toOne
    rw [hw, eval_const] at h
    exact h
  rw [← choice.coe_language] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- One state, one letter, the loop with weight `-1`. -/
def minusOne : Automaton 0 1 where
  initial := 0
  weight _ _ _ := some (-1)
  total _ _ := ⟨0, rfl⟩

/-- For both modes, the threshold `0` is not reached by `minusOne`. -/
example (m : Mode) : ¬ (minusOne.language m).ThresholdNonemptyAtLeast 0 := by
  rintro ⟨w, hw⟩
  have hdet : minusOne.toNA.toLTS.Deterministic := by
    constructor
    intro _ _ s t _ _
    exact Fin.ext (by have := s.isLt; have := t.isLt; omega)
  let r : minusOne.Run w := ⟨fun _ ↦ 0, ⟨rfl, fun _ ↦ rfl⟩⟩
  have hr : r.weights = fun _ ↦ (-1 : ℝ) := by
    funext i
    norm_num [Automaton.Run.weights, minusOne, r]
  have hval : (minusOne.language m w : EReal) = (-1 : ℝ) := by
    rw [minusOne.coe_language, minusOne.score_deterministic hdet m w r, hr, eval_const]
  have : minusOne.language m w = -1 := by exact_mod_cast hval
  rw [this] at hw
  norm_num at hw

end CSLibExtTest.Automata.MeanPayoffNonemptiness
