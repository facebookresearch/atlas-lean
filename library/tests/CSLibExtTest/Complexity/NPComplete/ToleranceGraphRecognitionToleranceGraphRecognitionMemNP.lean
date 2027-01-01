/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for tolerance graph recognition

A three-vertex path has a real tolerance representation and an NP certificate.
Self-loops and undecodable bitstrings are rejected. Interval calculations test both overlap cases.
-/

namespace CSLibExtTest.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP

open MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition
open MetaMathlibExt.BitstringEncoding

private theorem path_feasible : ToleranceGraphRecognitionFeasible (3, [(0, 1), (1, 2)]) := by
  refine ⟨fun v => (v.val : ℝ), fun v => (v.val : ℝ) + 2, fun _ => 1, ?_, ?_⟩
  · intro v
    change (v.val : ℝ) ≤ (v.val : ℝ) + 2 ∧ (0 : ℝ) < 1
    constructor
    · linarith
    · norm_num
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      norm_num [Graph, Cslib.Complexity.Karp.edgeGraph, overlap] at *

private theorem path_accepts : toleranceGraphRecognitionDec
    (bitEncode ((3, [(0, 1), (1, 2)]) : ToleranceGraphRecognitionInstance)) = true := by
  classical
  simp only [toleranceGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by norm_num [WellFormed], path_feasible⟩

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((3, [(0, 1), (1, 2)]) :
        ToleranceGraphRecognitionInstance)).length ∧
      R (bitEncode ((3, [(0, 1), (1, 2)]) : ToleranceGraphRecognitionInstance), w) := by
  obtain ⟨p, R, hR, hchar⟩ := toleranceGraphRecognition_mem_NP
  exact ⟨p, R, hR, (hchar _).mp path_accepts⟩

example : toleranceGraphRecognitionDec
    (bitEncode ((3, [(1, 1)]) : ToleranceGraphRecognitionInstance)) = false := by
  classical
  simp [toleranceGraphRecognitionDec, WellFormed]

example : toleranceGraphRecognitionDec [true] = false := by rfl

example : overlap 0 4 2 7 = 2 := by norm_num [overlap]

example : overlap 0 2 3 7 = 0 := by norm_num [overlap]

end CSLibExtTest.Complexity.NPComplete.ToleranceGraphRecognitionToleranceGraphRecognitionMemNP
