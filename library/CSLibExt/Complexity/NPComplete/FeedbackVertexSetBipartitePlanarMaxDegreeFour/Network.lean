/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.ClauseDrawing
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Directions

/-!
# A rectangular network of signed cells

A pair of bits at a cell specifies presence and polarity. Each cell owns the clauses for its
right and lower seams. A missing neighbor maps to the cell itself for totality, but no wire
uses this default.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

/-- Row and column indices of a cell. -/
public abbrev Index (m n : ℕ) := Fin m × Fin n

/-- The presence and sign of each dense slot. -/
public abbrev Matrix (m n : ℕ) := Index m n → Bool × Bool

variable {m n : ℕ}

/-- Move one step if possible, and stay put at the last index. -/
@[expose] public def bump (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

/-- Offset 1 points right, 2 points down, and 0 stays at the owning cell. -/
@[expose] public def shift (z : Index m n) (k : Fin 3) : Index m n :=
  if k = 1 then (z.1, bump z.2) else if k = 2 then (bump z.1, z.2) else z

/-- The cell has a neighbor on the right. -/
@[expose] public def east (z : Index m n) : Bool := decide (z.2.val + 1 < n)

/-- The cell has a neighbor below. -/
@[expose] public def south (z : Index m n) : Bool := decide (z.1.val + 1 < m)

/-- The cell is in column zero. -/
@[expose] public def first (z : Index m n) : Bool := decide (z.2.val = 0)

/-- The board of signed occurrences, with one copy of the fixed cell per matrix entry. -/
@[expose] public def board (M : Matrix m n) : Board (Index m n × Var) (Index m n × Row) where
  last := fun (z, c) => last (M z).1 (east z) c
  pin := fun (z, c) j =>
    (forbid (M z).1 (M z).2 (east z) (south z) (first z) c j).map fun b =>
      (((shift z (target c j).1, (target c j).2), slot c j), b)

/-- Each wire uses the prescribed destination, variable, and occurrence pair in the full
template. East and south wires require the corresponding neighbor, and the displacement
at the wired position is exactly the vector from the variable to the clause. -/
public theorem uses {M : Matrix m n} {z w : Index m n} {c : Row} {j : Fin 3}
    {x : Var} {i : Fin 12} {b : Bool} (h : (board M).Uses (z, c) j (w, x) i b) :
    w = shift z (target c j).1 ∧ x = (target c j).2 ∧ i = slot c j ∧
    j ≤ last true true c ∧ ((target c j).1 = 1 → east z) ∧ ((target c j).1 = 2 → south z) ∧
    ray (M w).2 x (i, b) = tip c j - variablePoint x := by
  obtain ⟨hj, hpin⟩ := h
  change j ≤ last (M z).1 (east z) c at hj
  simp only [board, Option.map_eq_some_iff, Prod.mk.injEq] at hpin
  obtain ⟨t, ht, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := hpin
  obtain ⟨hl, he, hs, hr⟩ := enabled _ _ _ _ _ c j t hj ht
  exact ⟨rfl, rfl, rfl, hl, he, hs, hr _ (fun h => by rw [h]; rfl)⟩

private theorem shift_inj {z w : Index m n} {k : Fin 3} (h : shift z k = shift w k)
    (hz : k = 1 → east z) (hz' : k = 2 → south z) (hw : k = 1 → east w) (hw' : k = 2 → south w) :
    z = w := by
  by_cases h₁ : k = 1
  · have a := of_decide_eq_true (hz h₁)
    have b := of_decide_eq_true (hw h₁)
    rw [shift, shift, ite_eq_left h₁, ite_eq_left h₁, bump, bump, dite_eq_left a,
      dite_eq_left b] at h
    exact Prod.ext (Prod.mk.inj h).1 (Fin.ext (Nat.succ.inj (Fin.mk.inj (Prod.mk.inj h).2)))
  by_cases h₂ : k = 2
  · have a := of_decide_eq_true (hz' h₂)
    have b := of_decide_eq_true (hw' h₂)
    rw [shift, shift, ite_eq_right h₁, ite_eq_right h₁, ite_eq_left h₂, ite_eq_left h₂,
      bump, bump, dite_eq_left a, dite_eq_left b] at h
    exact Prod.ext (Fin.ext (Nat.succ.inj (Fin.mk.inj (Prod.mk.inj h).1))) (Prod.mk.inj h).2
  simpa [shift, h₁, h₂] using h

/-- Each occurrence pair on this board is used at most once. -/
public theorem unique (M : Matrix m n) : (board M).Unique := by
  rintro ⟨z, c⟩ ⟨w, d⟩ j k ⟨v, x⟩ i b t h h'
  obtain ⟨hv, hx, hi, hj, hz, hz', _⟩ := uses h
  obtain ⟨hv', hx', hi', hk, hw, hw', _⟩ := uses h'
  obtain ⟨rfl, rfl⟩ := key_unique c d j k hj hk (hx.symm.trans hx') (hi.symm.trans hi')
  exact ⟨Prod.ext (shift_inj (hv.symm.trans hv') hz hz' hw hw') rfl, rfl⟩

/-- Each clause uses each variable at most once. -/
public theorem distinct (M : Matrix m n) : (board M).Distinct := by
  rintro ⟨z, c⟩ j k ⟨v, x⟩ i l b t h h'
  exact row_unique c j k (uses h).2.2.2.1 (uses h').2.2.2.1
    ((uses h).2.1.symm.trans (uses h').2.1)

/-- The board constraints are exactly the local cell constraints with neighboring inputs
read from the same assignment. -/
public theorem sat_iff (M : Matrix m n) (a : Index m n × Var → Bool) :
    (board M).Sat a ↔ ∀ z, Holds (M z).1 (M z).2 (east z) (south z) (first z)
      (fun x => a (z, x)) (a (shift z 1, 0)) (a (shift z 2, 1)) := by
  have read (z : Index m n) (c : Row) (j : Fin 3) :
      a (shift z (target c j).1, (target c j).2) =
        if (target c j).1 = 0 then a (z, (target c j).2)
        else if (target c j).1 = 1 then a (shift z 1, 0) else a (shift z 2, 1) := by
    have link : ∀ c j, (target c j).1 = 0 ∨ target c j = (1, 0) ∨ target c j = (2, 1) := by
      decide +kernel
    rcases link c j with h | h | h
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl
  constructor
  · intro h z c
    obtain ⟨j, hj, hw⟩ := h (z, c)
    refine ⟨j, hj, fun b hb => ?_⟩
    rw [← read]
    exact hw _ (slot c j) b (by simp [board, hb])
  · rintro h ⟨z, c⟩
    obtain ⟨j, hj, hw⟩ := h z c
    refine ⟨j, hj, ?_⟩
    rintro ⟨w, x⟩ i b hp
    simp only [board, Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨t, ht, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := hp
    rw [read]
    exact hw t ht

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
