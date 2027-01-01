/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ToleranceGraphRecognitionHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for SAT reducibility to TOLERANCE GRAPH RECOGNITION

One polynomial-time map sends a satisfiable formula to a yes-instance, and a formula differing from
it in one literal, a formula with an empty clause and a truncated input to no-instances. The cycle
on four vertices, which is not an interval graph, is a yes-instance; edge lists with a loop, a
repeated edge, a reversed copy of an edge or an end out of range are no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.ToleranceGraphRecognitionHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.ToleranceGraphRecognition

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    toleranceGraphRecognitionDec
      (f (encodeCNF [[(1, true), (2, true)], [(1, false)], [(2, true)]])) = true ∧
    toleranceGraphRecognitionDec
      (f (encodeCNF [[(1, true), (2, true)], [(1, false)], [(2, false)]])) = false ∧
    toleranceGraphRecognitionDec (f (encodeCNF [[]])) = false ∧
    toleranceGraphRecognitionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_toleranceGraphRecognition
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun i => decide (i = 2), by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
    grind
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : toleranceGraphRecognitionDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)]) : ToleranceGraphRecognitionInstance)) =
      true := by
  classical
  simp only [toleranceGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun v => [2, 0, 3, 1].getD v 0, fun v => [10, 12, 11, 13].getD v 0,
    fun v => [8, 12, 8, 12].getD v 1, ?_, ?_⟩
  · intro v
    change Fin 4 at v
    fin_cases v <;> norm_num
  · intro u v
    change Fin 4 at u v
    fin_cases u <;> fin_cases v <;> norm_num [Graph, Cslib.Complexity.Karp.edgeGraph, overlap]

example (es : List (ℕ × ℕ)) (h : es ∈ [[(0, 0)], [(0, 1), (0, 1)], [(0, 1), (1, 0)], [(0, 2)]]) :
    toleranceGraphRecognitionDec (bitEncode ((2, es) : ToleranceGraphRecognitionInstance)) =
      false := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [toleranceGraphRecognitionDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.ToleranceGraphRecognitionHardness
