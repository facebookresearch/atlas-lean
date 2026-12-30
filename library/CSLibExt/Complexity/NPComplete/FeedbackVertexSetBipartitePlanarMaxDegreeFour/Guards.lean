/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Numbering

/-!
# An edge test with a fixed Boolean table

For given offsets, only a fixed number of bits matter: the presence and sign of a literal,
the three boundary flags, and whether the second cell equals the first or its prescribed
neighbor. Separate those tests from the finite table so the polynomial-time proof does not
need a machine for arbitrary functions on board vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Sum

/-- The relevant neighbor offset of an outgoing wire, or zero for a variable vertex. -/
@[expose] public def delta : Offset → Fin 3
  | inl _ => 0
  | inr (c, j) => (target c j).1

/-- Edge table for two offsets. The last two flags say whether the destination cell is the
source cell and whether it is the cell indicated by `delta`, respectively. -/
@[expose] public def table (o o' : Offset) (hit pos e s f same near : Bool) : Bool :=
  match o, o' with
  | inl u, inl v => same && decide (Board.next (X := Var) (C := Row) (inl u) = inl v)
  | inr (c, j), inr (d, k) => same && decide
      (c = d ∧ j + 1 = k ∧ j ≤ last hit e c ∧ k ≤ last hit e c)
  | inr (c, j), inl ((x, i), b) => near && decide
      (j ≤ last hit e c ∧ forbid hit pos e s f c j = some b ∧ (target c j).2 = x ∧ slot c j = i)
  | inl _, inr _ => false

/-- Successor position with the same last-index convention as `bump`, computed on naturals. -/
@[expose] public def following (n i : ℕ) := if i + 1 < n then i + 1 else i

/-- Raw edge test for the vertex at row `i`, column `j` with offset `o` and that at row
`k`, column `l` with offset `o'`. The bits represent a rectangle of height `m` and width `n`. -/
@[expose] public def test (m n : ℕ) (bits : List Bool) (i j : ℕ) (o : Offset)
    (k l : ℕ) (o' : Offset) : Bool :=
  let a := flags n bits i j
  let r := if delta o = 2 then following m i else i
  let c := if delta o = 1 then following n j else j
  table o o' a.1 a.2 (decide (j + 1 < n)) (decide (i + 1 < m)) (decide (j = 0))
    (decide (i = k) && decide (j = l)) (decide (r = k) && decide (c = l))

variable {m n : ℕ}

private theorem shift_val (z : Index m n) (d : Fin 3) :
    (shift z d).1.val = (if d = 2 then following m z.1.val else z.1.val) ∧
    (shift z d).2.val = (if d = 1 then following n z.2.val else z.2.val) := by
  have h {k : ℕ} (i : Fin k) : (bump i).val = following k i.val := by
    unfold bump following
    split <;> rfl
  by_cases h₁ : d = 1
  · simp [shift, h₁, h]
  by_cases h₂ : d = 2
  · simp [shift, h₂, h]
  simp [shift, h₁, h₂]

private theorem table_iff (M : Matrix m n) (z w : Index m n) (o o' : Offset) :
    table o o' (M z).1 (M z).2 (east z) (south z) (first z) (decide (z = w))
      (decide (shift z (delta o) = w)) = true ↔
    (board M).Edge (unpack.symm (z, o)) (unpack.symm (w, o')) := by
  rcases o with ⟨⟨x, i⟩, b⟩ | ⟨c, j⟩ <;> rcases o' with ⟨⟨y, l⟩, t⟩ | ⟨d, k⟩
  · simp [unpack, table, Board.Edge, Board.next, Board.Active, and_assoc]
  · simp [unpack, table, Board.Edge, Board.next, Board.Active]
  · simp [unpack, table, Board.Edge, Board.next, Board.Uses, board, delta, Option.map_eq_some_iff]
    grind
  · by_cases he : z = w
    · subst w
      simp [unpack, table, Board.Edge, Board.next, Board.Active, board]
      grind
    · simp [unpack, table, Board.Edge, Board.next, Board.Active, he]

/-- The raw test computes precisely the directed edge relation on valid row and column
indices for every payload, including a truncated payload. -/
public theorem test_iff (bits : List Bool) (z w : Index m n) (o o' : Offset) :
    test m n bits z.1.val z.2.val o w.1.val w.2.val o' = true ↔
    (board (matrix m n bits)).Edge (unpack.symm (z, o)) (unpack.symm (w, o')) := by
  rw [← table_iff]
  have eq (a : Index m n) : decide (a = w) =
      (decide (a.1.val = w.1.val) && decide (a.2.val = w.2.val)) := by
    simp [Prod.ext_iff, Fin.ext_iff]
  rw [eq z, eq (shift z (delta o)), (shift_val z _).1, (shift_val z _).2]
  rfl

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
