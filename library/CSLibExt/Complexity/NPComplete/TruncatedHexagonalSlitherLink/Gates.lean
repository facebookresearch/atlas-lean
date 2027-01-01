/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

/-!
# A crossing of two bits using staggered sums

At a horizontal passage through a triangle, a bit chooses between going straight and
visiting the third vertex. A dodecagon can then test the sum of two bits minus the bit
between them on the next row. Three of these tests implement XOR: for inputs `a,b`,
choose `t` so that `a+t = u+1`, `b+t = v+1` and `u+v = z`. The bits force `z = a XOR b`.
The two lower XORs recover the inputs on opposite sides of the tile. When counting a hit,
replace the first XOR with addition without overflow and the lower right XOR with a copy.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- A position and a code: 0 and 1 pin a bit, 2 and 3 prescribe a staggered sum. -/
abbrev Mark := ℕ × ℕ × ℕ

/-- A bit at each lattice point. Only positions with even coordinate sum are read. -/
abbrev BitsAt := ℕ → ℕ → Fin 2

/-- Satisfaction of a triangle pin or a dodecagon sum. -/
def Reads (d : BitsAt) (x y k : ℕ) : Prop :=
  if k < 2 then (d x y).val = k else
    (d x y).val + (d (x + 2) y).val = (d (x + 1) (y + 1)).val + (k - 2)

/-- Local coordinates of the crossing. The upper inputs are `(6,0)` and `(10,0)`;
the lower outputs at `(2,8)` and `(14,8)` connect to the next two tiles. -/
def crossing (count : Bool) : List Mark :=
  [(4,0,0), (12,0,0), (3,1,0), (13,1,0), (4,0,2), (10,0,2), (3,1,2), (11,1,2),
   (7,1,2), (4,2,3), (6,2,3), (5,3,2), (9,3,2),
   (4,4,0), (12,4,0), (3,5,0), (13,5,0), (2,6,0), (14,6,0), (1,7,0), (15,7,0),
   (4,4,2), (10,4,2), (3,5,2), (11,5,2), (2,6,2), (12,6,2), (1,7,2), (13,7,2)] ++
  if count then [(8,0,0), (6,0,2), (8,0,2), (10,2,0), (11,3,0), (8,2,2)]
  else [(6,0,3), (8,0,3), (8,2,3), (10,2,3)]

/-- A mark and all the bits needed to evaluate it fit in a `16 × 8` rectangle, apart
from the two output positions on its lower edge. -/
def InTile (x y : ℕ) : Prop := (x < 16 ∧ y < 8) ∨ ((x = 2 ∨ x = 14) ∧ y = 8)

/-- **Footprint of the crossing.** Its tests all begin at down-pointing sites. -/
theorem crossing_bounds (count : Bool) :
    ∀ p ∈ crossing count, p.2.2 ≤ 3 ∧ (p.1 + p.2.1) % 2 = 0 ∧ InTile p.1 p.2.1 ∧
      (2 ≤ p.2.2 → InTile (p.1 + 2) p.2.1 ∧ InTile (p.1 + 1) (p.2.1 + 1)) := by
  unfold InTile
  cases count <;> decide

/-- A satisfying assignment for a list of marks. -/
def Fits (d : BitsAt) (ms : List Mark) : Prop := ∀ p ∈ ms, Reads d p.1 p.2.1 p.2.2

/-- **Reading a crossing.** Its left output copies the right input, while its right output
adds that input to the left one exactly at an incidence. -/
theorem crossing_sound {d : BitsAt} {count : Bool} (h : Fits d (crossing count)) :
    d 2 8 = d 10 0 ∧
    (d 14 8).val = (d 6 0).val + (if count then (d 10 0).val else 0) := by
  cases count <;> simp [Fits, crossing, Reads] at h ⊢ <;> omega

private def pattern (count a b : Bool) : List (ℕ × ℕ) :=
  let z := a ^^ b
  let right := if count then z else a
  (if a then [(6,0), (5,1), (4,2)] else []) ++
  (if b then [(10,0), (11,1), (12,2)] else []) ++
  (if !count && !(a && b) then [(8,0)] else []) ++
  (if a && !b then [(7,1)] else []) ++ (if b && !a then [(9,1)] else []) ++
  (if z then [(8,2)] else []) ++
  (if !(a && z) then [(6,2)] else []) ++ (if !count && !(b && z) then [(10,2)] else []) ++
  (if a && b then [(5,3), (11,3)] else []) ++ (if !a && b then [(7,3)] else []) ++
  (if (a && !b) || (count && b) then [(9,3)] else []) ++
  (if b then [(6,4), (5,5), (4,6), (3,7), (2,8)] else []) ++
  (if right then [(10,4), (11,5), (12,6), (13,7), (14,8)] else [])

/-- **Filling a crossing.** For either setting of `count`, every pair of inputs giving
the prescribed binary sum has an assignment satisfying the tile with those four ports. -/
theorem crossing_complete (count a b r : Bool)
    (h : r.toNat = a.toNat + (count && b).toNat) :
    ∃ d : BitsAt, Fits d (crossing count) ∧ (d 6 0).val = a.toNat ∧
      (d 10 0).val = b.toNat ∧ (d 2 8).val = b.toNat ∧ (d 14 8).val = r.toNat := by
  refine ⟨fun x y => if (x,y) ∈ pattern count a b then 1 else 0, ?_⟩
  cases count <;> cases a <;> cases b <;> cases r <;> try contradiction
  all_goals
    unfold Fits Reads
    decide

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
