/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.BlockMap
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Face

/-!
# Addressing the cells of a crossing

The first north lead is a one-arm signal with its arm pointing south.
The main switch has width two, so the first trunk has offset −10. The
cut is one block west of this trunk at row −25 relative to the switch.
The half turn of this tile changes the cut to the top edge of the leaf,
with the first cell immediately east of the last and pointing south.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Stamp

open Block Tile

/-- Height and width of a crossing in individual cells. -/
def height : ℕ := 13056 * 521 * 2

def width : ℕ := 1536 * 521 * 2

/-- Convert geometric coordinates to the row and column expected by the encoder. -/
def rc (p : Point) : ℕ × ℕ := (p.2.toNat, p.1.toNat)

def cutBlock := put (dilate (64, 0)) 2 (-11, 185)

/-- A fixed patch table, with the cut in the upper left patch. -/
def sheet (paint : Location → Point → Paint) : Sheet where
  h := height
  w := width
  s := rc (corner cutBlock 1)
  z := rc (corner cutBlock 0)
  evenH := by decide
  evenW := by decide
  bounds := by decide +kernel
  startDir := 2
  paint l p := paint l (p.2, p.1)

/-- Offset of a patch in cell coordinates. -/
def shift (i j : ℕ) : Point := (width * (j : ℤ), height * (i : ℤ))

def Inside (p : Point) := 0 ≤ p.1 ∧ p.1 < width ∧ 0 ≤ p.2 ∧ p.2 < height

theorem cut_position :
    let v := dilate (64, 0)
    let leaf := (Core.outlet (w := 2) 0 - 1, (210 : ℤ) - 25)
    place (center v) 2 (corner leaf 2) = corner cutBlock 0 ∧
    place (center v) 2 (corner leaf 3) = corner cutBlock 1 ∧
    corner cutBlock 1 = corner cutBlock 0 + delta 1 := by
  decide +kernel

theorem inside_iff (b : Point) (k : Fin 4) :
    Inside (corner b k) ↔ Plan.Within (index b) := by
  fin_cases k <;> simp [Inside, corner, height, width, Plan.Within, index] <;> omega

variable (paint : Location → Point → Paint) (P : Plan)

def board := (sheet paint).matrix.stencil.board P.rows P.cols P.bits

/-- The cells are exactly the rectangular array of patch-sized rectangles. -/
theorem size : rows (board paint P) = P.rows * height ∧ cols (board paint P) = P.cols * width := by
  rw [board, Matrix.board, Board.height,
    Board.width (Nat.mul_pos P.height (by change 0 < height; decide))]
  exact ⟨rfl, rfl⟩

/-- From any cell recover the patch and the cell inside it. -/
theorem decompose (x : Cell (board paint P)) :
    ∃ i j p, i < P.rows ∧ j < P.cols ∧ Inside p ∧ pos x = shift i j + p := by
  have a := x.1.isLt.trans_le (size paint P).1.le
  have b := x.2.isLt.trans_le (size paint P).2.le
  refine ⟨x.1.val / height, x.2.val / width, (x.2.val % width, x.1.val % height), ?_⟩
  simp only [Inside, pos, shift, height, width, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Nat.cast_mul, Nat.cast_ofNat] at a b ⊢
  norm_num at a b ⊢
  omega

/-- Local ink is exactly what is read back from the serialized grid. -/
theorem read {x : Cell (board paint P)} {i j : ℕ} {p : Point}
    (hp : Inside p) (hx : pos x = shift i j + p) :
    entry (board paint P) x = (sheet paint).ink (P.flags i j) (rc p) := by
  revert x
  rw [board, Matrix.board]
  intro x hx
  rw [Board.read (Nat.mul_pos P.height (by change 0 < height; decide))]
  have row : x.1.val = height * i + p.2.toNat := by
    have := congrArg Prod.snd hx
    simp only [shift, pos, Prod.snd_add] at this
    unfold Inside at hp
    rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp.2.2.1]
    exact this
  have col : x.2.val = width * j + p.1.toNat := by
    have := congrArg Prod.fst hx
    simp only [shift, pos, Prod.fst_add] at this
    rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp.1]
    exact this
  have hr : p.2.toNat < height := by unfold Inside at hp; omega
  have hc : p.1.toNat < width := by unfold Inside at hp; omega
  change (sheet paint).ink (locatePatch P.rows P.cols P.bits (x.1.val / height) (x.2.val / width))
    (x.1.val % height, x.2.val % width) = _
  rw [row, col, Nat.mul_add_div (by decide : 0 < height), Nat.mul_add_div (by decide : 0 < width),
    Nat.mul_add_mod, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hc]
  rfl

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Stamp
