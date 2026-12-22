/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionBOneCPGRecognitionMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for B₁-CPG graph recognition

Two bent paths meet at an endpoint, and a third path represents an isolated vertex.
The certificate theorem accepts the encoding of their contact graph and rejects malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

open BitstringEncoding
open CliqueBOneVPG (BendPath legPoints pathPoints)
open PartitionIntoCliquesBZeroCPG (double)

private abbrev instanceWithIsolate : BOneCPGRecognitionInstance := (3, [(0, 1)])

private def testPath (u : Fin 3) : BendPath :=
  if u.val = 0 then ((0, 0), (1, 0), (1, 1))
  else if u.val = 1 then ((1, 1), (2, 1), (2, 2))
  else ((4, 0), (4, 1), (5, 1))

private theorem feasibleWithIsolate : BOneCPGRecognitionFeasible instanceWithIsolate := by
  refine ⟨testPath, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> norm_num [testPath, IsOneBendPath]
  · intro u v hne
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨r, hr, hs⟩
    obtain ⟨x, y⟩ := r
    fin_cases u <;> fin_cases v <;> try exact hne rfl
    all_goals
      norm_num [interiorPoints, pathPoints, legPoints, double, testPath, Set.mem_sdiff,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
      omega
  · intro u v hne
    change (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)])) ↔ _
    fin_cases u <;> fin_cases v <;> try exact (hne rfl).elim
    all_goals
      norm_num [testPath, Set.Nonempty, pathPoints, legPoints]
    all_goals
      first
      | exact ⟨1, 1, by omega⟩
      | intros
        omega

example :
    ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode instanceWithIsolate).length ∧
        R (bitEncode instanceWithIsolate, w)) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode ((3, [(0, 1), (1, 0)]) :
        BOneCPGRecognitionInstance)).length → ¬ R (bitEncode ((3, [(0, 1), (1, 0)]) :
          BOneCPGRecognitionInstance), w)) ∧
      ∀ w : List Bool, w.length ≤ p.eval 0 → ¬ R ([], w) := by
  classical
  obtain ⟨p, R, hR, h⟩ := bOneCPGRecognition_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_, ?_⟩
  · simp only [bOneCPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by norm_num [WellFormed, instanceWithIsolate], feasibleWithIsolate⟩
  · intro w hw hYes
    have hh := (h _).mpr ⟨w, hw, hYes⟩
    simp only [bOneCPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq] at hh
    exact (hh.1.2 (0, 1) (by simp)).2.2.2 (by simp)
  · intro w hw hYes
    exact Bool.false_ne_true ((h []).mpr ⟨w, hw, hYes⟩)

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
