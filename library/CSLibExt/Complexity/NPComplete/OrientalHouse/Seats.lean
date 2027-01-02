/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.WhiteMap
public import CSLibExt.Complexity.NPComplete.OrientalHouse.MountTransfer
import Mathlib.Tactic.FinCases

/-!
# The facing sides of the switch bank

Each marked side faces a block removed for the switch. Its two corners
therefore remain together until the switch detour is inserted. The
numbering and separation established in block coordinates supply all the
geometric data for mounting the switches, leaving only their ink to check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Block Tile Net Switch

variable (P : Plan) (bond : Point → Point → Prop)

theorem at_hub (h) (j : Fin (2 * P.span h)) :
    (P.atContact bond h j).1.val + delta (P.atContact bond h j).2 =
      P.atBlock h (Core.column j, 0) := by
  change P.atBlock h (Core.track j 1) + delta (P.angle h + (face j + 2)) = _
  rw [rotate_add, rotate_add, ← Tile.step, add_assoc, (Core.ends (P.span_bounds h).2 j).2.1]
  unfold face
  split_ifs <;> simp [delta]

theorem unused_mark (j) : ¬(P.mat bond).Used (P.mark bond j).1 (P.mark bond j).2 := by
  obtain ⟨⟨h, k⟩, rfl⟩ := P.numbering.surjective j
  rw [mark_slot]
  intro used
  have on : P.white (P.atBlock h (Core.column k, 0)) := (P.at_hub bond h k) ▸ used.1
  have bound : 0 ≤ Core.column k ∧ Core.column k < P.span h := by
    unfold Core.column
    split <;> omega
  exact on.2 ⟨h, ⟨(Core.column k).toNat, by omega⟩, by rw [Int.toNat_of_nonneg bound.1]⟩

/-- Ink required only on the removed rows, before inserting their detours. -/
def MarkedRows (U : Point → ℕ × ℕ) := ∀ h (j : Fin (2 * P.span h)),
  U (place (P.baseBlock h) (P.angle h) ((sink j).2, (sink j).1)) =
    (6, sinkClue (frame (P.angle h)) j) ∧
  U (place (P.baseBlock h) (P.angle h) ((source j).2, (source j).1)) =
    (6, sourceClue (frame (P.angle h)) j)

theorem rectangles (paint : Location → Point → Paint) (U : Point → ℕ × ℕ) (ink : P.MarkedRows U) :
    MountTransfer.Rectangles P.drawing.circuit.expand.net (Stamp.board paint P)
      (P.mat bond) (P.mark bond) U := by
  refine ⟨521 * 13056 * P.rows, 521 * 1536 * P.cols, P.drawing.Hub, P.span, P.baseBlock,
    P.angle, P.numbering, ?_, ?_, P.span_bounds, ?_, ?_, ?_, P.numbering_next, ?_, ink⟩
  · rw [(Stamp.size paint P).1]; unfold Stamp.height; omega
  · rw [(Stamp.size paint P).2]; unfold Stamp.width; omega
  · intro h p hp
    have on := (P.placed h hp).1
    simpa only [InGrid, atBlock, Nat.cast_mul, Nat.cast_ofNat] using on
  · exact fun _ _ _ _ => P.disjoint
  · intro p
    change P.white p ↔ _
    simp only [white, InGrid, atBlock, Nat.cast_mul, Nat.cast_ofNat]
  · intro h j
    rw [mark_slot]
    exact ⟨rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
