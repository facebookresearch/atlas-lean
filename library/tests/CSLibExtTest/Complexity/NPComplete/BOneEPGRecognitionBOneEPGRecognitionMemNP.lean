/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionBOneEPGRecognitionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

open BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open BkVPGRecognition (BkVPGInstance Graph GridAdj IsGridPath WellFormed bends)
open ComplexityTheory (IsPolyTime)

private abbrev pathAndIsolate : BkVPGInstance := (4, [(0, 1), (1, 2)])

private abbrev withLoop : BkVPGInstance := (4, [(0, 1), (1, 2), (3, 3)])

-- The middle path turns. The two end paths share its two edges in reverse
-- orientation, and meet each other only at the bend.
private def drawing (v : Fin 4) : List (ℕ × ℕ) :=
  [[(1, 0), (0, 0)], [(0, 0), (1, 0), (1, 1)], [(1, 1), (1, 0)], [(0, 0)]].getD v.val []

private def commonEdge (P Q : List (ℕ × ℕ)) : Prop :=
  ∃ e ∈ P.zip P.tail, e ∈ Q.zip Q.tail ∨ (e.2, e.1) ∈ Q.zip Q.tail

set_option synthInstance.maxSize 1024 in
private theorem drawing_edges : ∀ u v : Fin 4, u ≠ v →
    ((u ≠ v ∧ ((u.val, v.val) ∈ pathAndIsolate.2 ∨ (v.val, u.val) ∈ pathAndIsolate.2)) ↔
      commonEdge (drawing u) (drawing v)) := by
  unfold commonEdge
  decide

private theorem accepts_path : bOneEPGRecognitionDec (bitEncode pathAndIsolate) = true := by
  simp only [bOneEPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, drawing, fun v => ⟨?_, ?_⟩, ?_⟩
  · revert v
    simp [Fin.forall_fin_succ, drawing, IsGridPath, GridAdj]
  · revert v
    simp [Fin.forall_fin_succ, drawing, bends]
  · intro u v huv
    rw [show SharesGridEdge (drawing u) (drawing v) ↔ commonEdge (drawing u) (drawing v) from
      ⟨fun ⟨p, q, hp, hq⟩ => ⟨(p, q), hp, hq⟩,
        fun ⟨⟨p, q⟩, hp, hq⟩ => ⟨p, q, hp, hq⟩⟩]
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using drawing_edges u v huv

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode pathAndIsolate).length ∧ R (bitEncode pathAndIsolate, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode withLoop).length →
      R (bitEncode withLoop, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := bOneEPGRecognition_mem_NP
  refine ⟨p, R, hR, (h _).mp accepts_path, ?_, ?_⟩
  · intro w hw
    rw [Bool.eq_false_iff]
    intro hr
    have hh := (h _).mpr ⟨w, hw, hr⟩
    simp only [bOneEPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq] at hh
    exact (by unfold withLoop WellFormed; decide : ¬ WellFormed withLoop) hh.1
  · intro w hw
    rw [Bool.eq_false_iff]
    intro hr
    have hh := (h [true]).mpr ⟨w, hw, hr⟩
    have hd : bitDecode (α := BkVPGInstance) [true] = none := rfl
    simp [bOneEPGRecognitionDec, hd] at hh

end MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition
