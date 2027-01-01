/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KDirGraphRecognitionMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for recognition with a fixed number of slopes -/

namespace MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition

open BitstringEncoding

example : kDirGraphRecognitionDec 2 ∈ Cslib.Complexity.NP :=
  kDirGraphRecognition_mem_NP 2 le_rfl

-- Collinear segments may meet at a single endpoint.
example : KDirGraphRecognitionFeasible 2 (2, [(0, 1)]) := by
  refine ⟨fun _ => 0, fun v => ((v.val : ℝ), 0), fun v => ((v.val : ℝ) + 1, 0),
    fun _ => 0, fun v => by simp, ?_⟩
  intro u v h
  have hm (w : Fin 2) : ((1, 0) : ℝ × ℝ) ∈
      SimpleGraph.Segment ((w.val : ℝ), 0) ((w.val : ℝ) + 1, 0) := by
    fin_cases w
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  refine iff_of_true ?_ ⟨_, hm u, hm v⟩
  change Fin 2 at u v
  fin_cases u <;> fin_cases v <;>
    simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

-- Reversing an edge does not make it a fresh edge.
example : kDirGraphRecognitionDec 2
    (bitEncode ((2, [(0, 1), (1, 0)]) : KDirGraphRecognitionInstance)) = false := by
  simp [kDirGraphRecognitionDec, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.KDirGraphRecognition
