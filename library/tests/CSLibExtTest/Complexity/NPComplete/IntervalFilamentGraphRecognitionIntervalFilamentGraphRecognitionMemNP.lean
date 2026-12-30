/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionIntervalFilamentGraphRecognitionMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certificate tests for interval filament graph recognition

The NP verifier must accept an edge with an isolated vertex and reject an edge list
that repeats the edge in the opposite orientation. It must also reject undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace IntervalFilamentGraphRecognitionIntervalFilamentGraphRecognitionMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

private def oneEdge : IntervalFilamentGraphRecognitionInstance := (3, [(0, 1)])
private def repeatedEdge : IntervalFilamentGraphRecognitionInstance := (3, [(0, 1), (1, 0)])

private theorem oneEdge_accepts : intervalFilamentGraphRecognitionDec (bitEncode oneEdge) =
    true := by
  have hw : WellFormed oneEdge := by
    unfold WellFormed oneEdge
    decide
  have hf : IntervalFilamentGraphRecognitionFeasible oneEdge := by
    let a (v : Fin 3) : ℝ := if v.val = 2 then 2 else 0
    let b (v : Fin 3) : ℝ := if v.val = 2 then 3 else 1
    refine ⟨a, b, fun _ _ => 0, ?_, ?_⟩
    · intro v
      by_cases h : v.val = 2 <;> norm_num [a, b, h, continuousOn_const]
    · have meet : ∃ x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 1, (0 : ℝ) = 0 := by
        exact ⟨0, by norm_num, rfl⟩
      have apart₁ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc 2 3) : False := by
        linarith [hx.1.2, hx.2.1]
      have apart₂ (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) 3 ∩ Set.Icc 0 1) : False :=
        apart₁ x ⟨hx.2, hx.1⟩
      intro u v h
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact (h rfl).elim
        | exact iff_of_true (by simp [Graph, oneEdge, Cslib.Complexity.Karp.edgeGraph]) meet
        | exact iff_of_false (by simp [Graph, oneEdge, Cslib.Complexity.Karp.edgeGraph])
            (fun ⟨x, hx, _⟩ => apart₁ x hx)
        | exact iff_of_false (by simp [Graph, oneEdge, Cslib.Complexity.Karp.edgeGraph])
            (fun ⟨x, hx, _⟩ => apart₂ x hx)
  simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

private theorem repeatedEdge_rejects :
    intervalFilamentGraphRecognitionDec (bitEncode repeatedEdge) = false := by
  have hw : ¬ WellFormed repeatedEdge := by
    intro h
    exact (h.2 (0, 1) (by simp [repeatedEdge])).2.2.2 (by simp [repeatedEdge])
  simp [intervalFilamentGraphRecognitionDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode oneEdge).length ∧ R (bitEncode oneEdge, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeatedEdge).length →
      R (bitEncode repeatedEdge, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval [true].length → R ([true], w) = false) := by
  obtain ⟨p, R, hp, h⟩ := intervalFilamentGraphRecognition_mem_NP
  have badDecode : bitDecode (α := IntervalFilamentGraphRecognitionInstance) [true] = none := rfl
  have bad : intervalFilamentGraphRecognitionDec [true] = false := by
    simp [intervalFilamentGraphRecognitionDec, badDecode]
  refine ⟨p, R, hp, (h _).mp oneEdge_accepts, ?_, ?_⟩
  · intro w hw
    cases hr : R (bitEncode repeatedEdge, w)
    · rfl
    · have := (h _).mpr ⟨w, hw, hr⟩
      simp [repeatedEdge_rejects] at this
  · intro w hw
    cases hr : R ([true], w)
    · rfl
    · have := (h _).mpr ⟨w, hw, hr⟩
      simp [bad] at this

end IntervalFilamentGraphRecognitionIntervalFilamentGraphRecognitionMemNP
end CSLibExtTest.Complexity.NPComplete
