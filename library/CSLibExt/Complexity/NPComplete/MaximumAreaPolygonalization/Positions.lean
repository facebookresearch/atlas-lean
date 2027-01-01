/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Clauses
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Positions of literal occurrences

A variable has an upper and a lower row of switches. Start at the
left of the upper row, move east, and return west in the lower row.
Even positions represent negative literals, odd positions positive
ones. Each occurrence uses its own pair of positions. The first 99
occurrences in the table are the literals of the 43 clauses of the
cell itself. The final eight occurrences connect to seams or pins.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Positions

open Clauses Clauses.Bit Equiv Equiv.Perm

/-- Row, left column, and number of positions on each of the two rows
of a variable cycle in the interior pattern. -/
def location : Bit → ℕ × ℕ × ℕ
  | .w => (82, 3, 16)
  | .n => (3, 3, 42)
  | .e => (74, 79, 22)
  | .s => (111, 3, 22)
  | .c => (78, 35, 22)
  | .r => (62, 79, 16)
  | .u => (40, 87, 12)
  | .d => (10, 87, 6)
  | .cf => (36, 11, 12)
  | .cg => (66, 27, 8)
  | .ch => (24, 27, 8)
  | .rf => (32, 55, 12)
  | .rg => (19, 71, 8)
  | .rh => (57, 71, 10)
  | .sf => (94, 23, 18)
  | .sg => (104, 3, 14)
  | .sh => (100, 31, 18)

/-- Total length of a variable cycle. -/
def size (v : Bit) := 2 * (location v).2.2

/-- For every bit `v`, the length `size v` of its variable cycle is nonzero. -/
instance instNeZeroSize (v : Bit) : NeZero (size v) := ⟨by cases v <;> decide⟩

/-- A position on a particular variable cycle in a single cell. -/
abbrev Place := Σ v : Bit, Fin (size v)

/-- Row and column of a switch square indexed by its position. -/
def square (p : Place) : ℕ × ℕ :=
  let (i, j, half) := location p.1
  if p.2.val < half then (i, j + 2 * p.2.val)
  else (i + 1, j + 2 * (2 * half - 1 - p.2.val))

/-- Signed variable assigned to a position. -/
def literal (p : Place) : Bit × Bool := (p.1, decide (p.2.val % 2 = 1))

/-- The eight literals for the seam clauses, in west, east, north, south
order. Opposite sides present opposite signs in matching slots. -/
def border : Clause Bit :=
  [(w, true), (w, false), (e, false), (e, true), (n, false), (n, true), (s, true), (s, false)]

/-- Select one switch for each occurrence. Indices in each successive
block of seven entries correspond to the three clauses of a NAND gate
in order. Then come the data pin and the eight boundary occurrences. -/
def seats (live neg : Bool) : List Place :=
  [ ⟨.w, 2⟩, ⟨.n, 82⟩, ⟨.cf, 0⟩, ⟨.w, 7⟩, ⟨.cf, 23⟩, ⟨.n, 81⟩, ⟨.cf, 3⟩,
    ⟨.w, 10⟩, ⟨.cf, 18⟩, ⟨.cg, 0⟩, ⟨.w, 15⟩, ⟨.cg, 15⟩, ⟨.cf, 17⟩, ⟨.cg, 3⟩,
    ⟨.n, 74⟩, ⟨.cf, 6⟩, ⟨.ch, 0⟩, ⟨.n, 73⟩, ⟨.ch, 3⟩, ⟨.cf, 11⟩, ⟨.ch, 15⟩,
    ⟨.cg, 6⟩, ⟨.ch, 10⟩, ⟨.c, 4⟩, ⟨.cg, 13⟩, ⟨.c, 1⟩, ⟨.ch, 9⟩, ⟨.c, 7⟩,
    ⟨.n, 62⟩, ⟨.c, 8⟩, ⟨.rf, 0⟩, ⟨.n, 61⟩, ⟨.rf, 3⟩, ⟨.c, 13⟩, ⟨.rf, 23⟩,
    ⟨.n, 52⟩, ⟨.rf, 6⟩, ⟨.rg, 0⟩, ⟨.n, 51⟩, ⟨.rg, 3⟩, ⟨.rf, 11⟩, ⟨.rg, 15⟩,
    ⟨.c, 16⟩, ⟨.rf, 18⟩, ⟨.rh, 0⟩, ⟨.c, 21⟩, ⟨.rh, 19⟩, ⟨.rf, 17⟩, ⟨.rh, 3⟩,
    ⟨.rg, 10⟩, ⟨.rh, 6⟩, ⟨.r, 8⟩, ⟨.rg, 9⟩, ⟨.r, 11⟩, ⟨.rh, 9⟩, ⟨.r, 7⟩,
    ⟨.w, 20⟩, ⟨.c, 42⟩, ⟨.sf, 8⟩, ⟨.w, 23⟩, ⟨.sf, 3⟩, ⟨.c, 39⟩, ⟨.sf, 13⟩,
    ⟨.w, 24⟩, ⟨.sf, 0⟩, ⟨.sg, 8⟩, ⟨.w, 29⟩, ⟨.sg, 5⟩, ⟨.sf, 35⟩, ⟨.sg, 13⟩,
    ⟨.c, 34⟩, ⟨.sf, 16⟩, ⟨.sh, 14⟩, ⟨.c, 33⟩, ⟨.sh, 17⟩, ⟨.sf, 33⟩, ⟨.sh, 1⟩,
    ⟨.sg, 24⟩, ⟨.sh, 34⟩, ⟨.s, 16⟩, ⟨.sg, 27⟩, ⟨.s, 3⟩, ⟨.sh, 31⟩, ⟨.s, 21⟩,
    ⟨.n, if neg then 43 else 42⟩, ⟨.d, 10⟩, ⟨.u, 2⟩,
    ⟨.n, if neg then 44 else 45⟩, ⟨.u, 1⟩, ⟨.d, 7⟩, ⟨.u, 7⟩,
    ⟨.r, 15⟩, ⟨.u, 14⟩, ⟨.e, 16⟩, ⟨.r, 30⟩, ⟨.e, 3⟩, ⟨.u, 13⟩, ⟨.e, 19⟩,
    ⟨.d, if live then 1 else 0⟩, ⟨.w, 1⟩, ⟨.w, 30⟩, ⟨.e, 20⟩, ⟨.e, 43⟩, ⟨.n, 2⟩, ⟨.n, 1⟩,
    ⟨.s, 41⟩, ⟨.s, 42⟩ ]

/-- The positions are distinct, with exactly the literal list specified
by the cell clauses and the eight additional signs. -/
theorem seats_ok (live neg : Bool) :
    (seats live neg).length = 107 ∧ (seats live neg).Nodup ∧
      (seats live neg).map literal = (localList live neg).flatten ++ border := by
  cases live <;> cases neg <;> decide +kernel

/-- Enumerate the seventeen bits of the local clause pattern. -/
instance instFintypeBit : Fintype Bit :=
  ⟨{w, n, e, s, c, r, u, d, cf, cg, ch, rf, rg, rh, sf, sg, sh}, by
    intro v; cases v <;> simp⟩

/-- Array address with row and column starting at zero. -/
abbrev Box (m k : ℕ) := Fin m × Fin k

/-- A switch in the array. -/
abbrev Index (m k : ℕ) := Box m k × Place

variable {m k : ℕ}

/-- Step forward on the current variable cycle. -/
def next : Perm (Index m k) :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun v => finRotate (size v))

/-- Read the row, column, variable and sign. -/
def label (x : Index m k) : Clauses.Name × Bool :=
  ((x.1.1, x.1.2, x.2.1), (literal x.2).2)

/-- Precisely the positions of one variable belong to the same cycle. -/
theorem cycle_iff (x y : Index m k) :
    next.SameCycle x y ↔ (label x).1 = (label y).1 := by
  constructor
  · intro h
    exact (sameCycle_setoid_le_iff (τ := next)
      (s := Setoid.ker fun x : Index m k => (label x).1)).mpr (fun _ => rfl) h
  rintro h
  rcases x with ⟨⟨i, j⟩, v, a⟩
  rcases y with ⟨⟨i', j'⟩, v', a'⟩
  simp only [label, Prod.mk.injEq, Fin.val_inj] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  have hs : 2 ≤ size v := by cases v <;> decide
  have hc : (finRotate (size v)).SameCycle a a' :=
    (isCycle_finRotate_of_le hs).sameCycle
      (mem_support.mp (by rw [support_finRotate_of_le hs]; simp))
      (mem_support.mp (by rw [support_finRotate_of_le hs]; simp))
  let embed := fun t : Fin (size v) => (((i, j), ⟨v, t⟩) : Index m k)
  exact (sameCycle_setoid_le_iff (τ := finRotate (size v))
    (s := Setoid.comap embed (SameCycle.setoid next))).mpr
    (fun _ => sameCycle_apply_right.mpr (.refl _ _)) hc

/-- The sign alternates even at the wrap to position zero. -/
theorem alternate (x : Index m k) : (label (next x)).2 = !(label x).2 := by
  rcases x with ⟨u, v, a⟩
  change decide ((finRotate (size v) a).val % 2 = 1) = !decide (a.val % 2 = 1)
  revert a
  cases v <;> decide +kernel

/-- The selected position in a particular mask. -/
def seat (live neg : Bool) (i : Fin 107) : Place :=
  (seats live neg)[i.val]'(by rw [(seats_ok live neg).1]; exact i.isLt)

/-- Different occurrences have different switches. -/
theorem injective (live neg : Bool) : Function.Injective (seat live neg) := by
  intro i j h
  apply Fin.ext
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp (seats_ok live neg).2.1
    (a₁ := ⟨i, by rw [(seats_ok live neg).1]; exact i.isLt⟩)
    (a₂ := ⟨j, by rw [(seats_ok live neg).1]; exact j.isLt⟩) h)

/-- Read the slot in an array given its mask and its cell. -/
def select (b : List Bool) (u : Box m k) (i : Fin 107) : Index m k :=
  let a := Layout.mode m k b u.1 u.2
  (u, seat (a.pos || a.neg) a.neg i)

/-- The switches selected in an array determine the cell and slot uniquely. -/
theorem select_inj {b : List Bool} {u v : Box m k} {i j : Fin 107}
    (h : select b u i = select b v j) : u = v ∧ i = j := by
  obtain rfl := congrArg Prod.fst h
  exact ⟨rfl, injective _ _ (congrArg Prod.snd h)⟩

/-- Unused incidences on the rectangle boundary are suppressed.
The negative west and positive east occurrences remain as pins. -/
def enabled (a : Layout.Mode) (i : Fin 107) : Bool :=
  if i.val < 99 then true else
  if i.val = 99 then !a.west else
  if i.val = 100 then true else
  if i.val = 101 then !a.east else
  if i.val = 102 then true else
  if i.val < 105 then !a.north else !a.south

/-- A switch is live when it is the seat of an enabled occurrence. -/
def active (b : List Bool) (x : Index m k) : Bool :=
  decide (∃ i : Fin 107, enabled (Layout.mode m k b x.1.1 x.1.2) i ∧ select b x.1 i = x)

/-- The activation test at a selected switch reduces to the boundary flags. -/
theorem active_select (b : List Bool) (u : Box m k) (i : Fin 107) :
    active b (select b u i) = enabled (Layout.mode m k b u.1 u.2) i := by
  apply Bool.eq_iff_iff.mpr
  rw [active, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain rfl := (select_inj he).2
    exact hj
  · exact fun h => ⟨i, h, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Positions
