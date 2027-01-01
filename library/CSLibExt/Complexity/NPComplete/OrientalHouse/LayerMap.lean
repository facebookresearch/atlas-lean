/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Pattern

/-!
# Reading a crossing in its own coordinates

Translations commute with tile indices, rotated block positions and the
cell offsets of their corners. The local signal pattern therefore also
determines the exact switch rectangles and the single cut flag.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block

variable (P : Plan)

/-- Translation of one patch, measured in blocks. -/
def move (i j : ℕ) := center (offset i j) - (260, 260)

theorem index_move (i j : ℕ) (p : Point) : index (move i j + p) = offset i j + index p := by
  simp only [index, move, center, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  omega

theorem put_move (i j : ℕ) (v p : Point) d :
    put (offset i j + v) d p = move i j + put v d p := by
  simp only [put, move, center, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  omega

theorem corner_move (i j : ℕ) (p : Point) d :
    corner (move i j + p) d = Stamp.shift i j + corner p d := by
  simp only [move, center, offset, corner, Stamp.shift, Stamp.width, Stamp.height,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Nat.cast_mul,
    Nat.cast_ofNat]
  omega

theorem block_decompose (p : Point) (on : P.InGrid p) :
    ∃ i j q, i < P.rows ∧ j < P.cols ∧ Within (index q) ∧ p = move i j + q := by
  let i := (index p).2.toNat / 13056
  let j := (index p).1.toNat / 1536
  have h := (P.in_grid p).mp on
  refine ⟨i, j, p - move i j, ?_, ?_, ?_, (add_sub_cancel _ _).symm⟩
  · unfold OnBoard at h; unfold i; omega
  · unfold OnBoard at h; unfold j; omega
  have he := index_move i j (p - move i j)
  rw [add_sub_cancel] at he
  simp only [offset, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
  unfold Within
  unfold OnBoard at h
  unfold i j at *
  omega

theorem patch_wheel {i j v} (hi : i < P.rows) (hj : j < P.cols) (hv : Within v) (T W) :
    ((P.flags i j).Placed v T (some true) ∧ W ∈ wheels T.shape) ↔
      ∃ h, (P.station h).val = offset i j + v ∧ P.form (P.home h) = T ∧ P.drawing.wheel h = W := by
  rw [P.patch_face hi hj hv]
  constructor
  · rintro ⟨⟨⟨(_ | _), w⟩ | z, pos, rfl, mode⟩, hw⟩
    · obtain ⟨h, e, rfl⟩ := P.drawing.wheel_exists w W hw
      have station : P.station h = w := e
      exact ⟨h, (congrArg Subtype.val station).trans pos, by rw [home, station], rfl⟩
    · cases mode
    · cases mode
  rintro ⟨h, e, rfl, rfl⟩
  exact ⟨⟨P.home h, e, rfl, rfl⟩, P.drawing.wheel_mem h⟩

theorem slit_iff {i j v} (hv : Within v) (h) (e : (P.station h).val = offset i j + v) :
    P.slit h = (P.drawing.wheel h).cut
      ((P.flags i j).north && (P.flags i j).west && decide (v = dilate (64, 0))) := by
  unfold slit
  rw [e]
  apply congrArg (P.drawing.wheel h).cut
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, flags, locatePatch, decide_eq_true_eq,
    Prod.ext_iff, offset, dilate, Prod.fst_add, Prod.snd_add]
  unfold Within at hv
  omega

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
