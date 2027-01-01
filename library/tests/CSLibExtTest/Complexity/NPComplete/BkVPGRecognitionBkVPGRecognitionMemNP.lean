/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BkVPGRecognitionBkVPGRecognitionMemNP
import Mathlib.Tactic.FinCases

/-!
# Certificate tests for B_k-VPG recognition

The verifier accepts the three-vertex path with an isolated vertex, and rejects a duplicate
edge and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.BkVPGRecognitionBkVPGRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

private abbrev instanceWithIsolate : BkVPGInstance := (4, [(0, 1), (1, 2)])

private def drawing (v : Fin 4) : List (ℕ × ℕ) :=
  if v = 3 then [(10, 3)] else [(v.val, 0), (v.val + 1, 0)]

set_option synthInstance.maxSize 1024 in
private theorem drawing_edges : ∀ (u v : Fin 4) (_ : u ≠ v),
    ((u.val, v.val) ∈ instanceWithIsolate.2 ∨ (v.val, u.val) ∈ instanceWithIsolate.2) ↔
      ∃ p ∈ drawing u, p ∈ drawing v := by
  decide

private theorem accepted (k : ℕ) :
    bkVPGRecognitionDec k (bitEncode instanceWithIsolate) = true := by
  simp only [bkVPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, ⟨drawing, ?_, ?_⟩⟩
  · intro v
    fin_cases v <;> simp [drawing, IsGridPath, GridAdj, bends]
  · intro u v h
    have he := drawing_edges u v h
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph, h] using he

private def duplicateEdge : BkVPGInstance := (4, [(0, 1), (1, 2), (1, 2)])

private theorem duplicate_rejected (k : ℕ) :
    bkVPGRecognitionDec k (bitEncode duplicateEdge) = false := by
  have h : ¬ WellFormed duplicateEdge := by unfold WellFormed; decide
  simp [bkVPGRecognitionDec, bitDecode_bitEncode, h]

private theorem truncated_rejected (k : ℕ) : bkVPGRecognitionDec k [true] = false := by
  have h : bitDecode (α := BkVPGInstance) [true] = none := rfl
  simp [bkVPGRecognitionDec, h]

example (k : ℕ) : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode instanceWithIsolate).length ∧
      R (bitEncode instanceWithIsolate, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode duplicateEdge).length →
      R (bitEncode duplicateEdge, w) = false) ∧
    (∀ w, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := bkVPGRecognition_mem_NP k
  refine ⟨p, R, hR, (h _).mp (accepted k), ?_, ?_⟩
  · intro w hw
    exact Bool.eq_false_iff.mpr fun hyes => by
      have hh := (h _).mpr ⟨w, hw, hyes⟩
      rw [duplicate_rejected] at hh
      contradiction
  · intro w hw
    exact Bool.eq_false_iff.mpr fun hyes => by
      have hh := (h [true]).mpr ⟨w, hw, hyes⟩
      rw [truncated_rejected] at hh
      contradiction

end CSLibExtTest.Complexity.NPComplete.BkVPGRecognitionBkVPGRecognitionMemNP
