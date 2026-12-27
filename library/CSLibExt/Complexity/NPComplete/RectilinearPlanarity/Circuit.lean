/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateRows

/-!
# Columns passing through a sequence of gates

Work first on the right half of a symmetric array. Below and
above the gates, unit arches join each column to its mirror.
The lowest and highest arches are for the outermost column.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

/-- Starting row of gate `i` following the lower arches. -/
def rowBase (c i : ℕ) := c + 3 + 12 * i

/-- The gate at an index, defaulting to the all-default tuple. -/
def gateAt (gs : List Gate) (i : ℕ) := gs[i]?.getD default

/-- Vertical magnitudes for `c` variable columns and `n` gates. -/
def wireWV (c n x y : ℕ) : ℕ :=
  if y < c + 3 then if x < c ∧ c + 3 ≤ y + x then 1 else 0
  else if rowBase c n ≤ y then if x < c ∧ y ≤ rowBase c n + x then 1 else 0
  else gateWV c x ((y - (c + 3)) % 12)

/-- Horizontal magnitudes for the arches and the individual gates. -/
def wireWH (c : ℕ) (gs : List Gate) (x y : ℕ) : ℕ :=
  if y < c + 3 then if 3 ≤ y ∧ y + x < c + 3 then 1 else 0
  else if rowBase c gs.length ≤ y then
    if rowBase c gs.length + x ≤ y ∧ y < rowBase c gs.length + c then 1 else 0
  else gateWH c (gateAt gs ((y - (c + 3)) / 12)) x ((y - (c + 3)) % 12)

/-- Vertical signed values for the right half, positive upwards. -/
def wireV (c : ℕ) (gs : List Gate) (a : ℕ → Bool) (x y : ℕ) : ℤ :=
  if y < c + 3 then if x < c ∧ c + 3 ≤ y + x then spin (a x) else 0
  else if rowBase c gs.length ≤ y then
    if x < c ∧ y ≤ rowBase c gs.length + x then spin (a x) else 0
  else gateV c (gateAt gs ((y - (c + 3)) / 12)) a x ((y - (c + 3)) % 12)

/-- Horizontal signed values for the right half, positive rightwards.
The arches return above the last gate with the opposite sign. -/
def wireH (c : ℕ) (gs : List Gate) (a : ℕ → Bool) (x y : ℕ) : ℤ :=
  if y < c + 3 then if 3 ≤ y ∧ y + x < c + 3 then spin (a (c + 2 - y)) else 0
  else if rowBase c gs.length ≤ y then
    if rowBase c gs.length + x ≤ y ∧ y < rowBase c gs.length + c then
      -spin (a (y - rowBase c gs.length)) else 0
  else gateH c (gateAt gs ((y - (c + 3)) / 12)) a x ((y - (c + 3)) % 12)

/-- The prescribed signs realize both arrays of magnitudes everywhere. -/
theorem wire_sizes (c : ℕ) (gs : List Gate) (a : ℕ → Bool) (x y : ℕ) :
    (wireV c gs a x y).natAbs = wireWV c gs.length x y ∧
    (wireH c gs a x y).natAbs = wireWH c gs x y := by
  have hs (i : ℕ) : (spin (a i)).natAbs = 1 := by cases a i <;> rfl
  have h := gate_sizes c (gateAt gs ((y - (c + 3)) / 12)) a x ((y - (c + 3)) % 12)
  unfold wireV wireH wireWV wireWH
  split_ifs <;> simp [hs,h]

/-- All wires have weight at most two. -/
theorem wire_small (c : ℕ) (gs : List Gate) (x y : ℕ) :
    wireWV c gs.length x y ≤ 2 ∧ wireWH c gs x y ≤ 2 := by
  have h := gate_small c (gateAt gs ((y - (c + 3)) / 12)) x ((y - (c + 3)) % 12)
  unfold wireWV wireWH
  split_ifs <;> simp [h]

/-- Both magnitudes vanish at column `x ≥ c + 2`, at row `y < 3`, or at row `y ≥ rowBase
c gs.length + c`. -/
theorem wire_blank (c : ℕ) (gs : List Gate) (x y : ℕ)
    (hb : c + 2 ≤ x ∨ y < 3 ∨ rowBase c gs.length + c ≤ y) :
    wireWV c gs.length x y = 0 ∧ wireWH c gs x y = 0 := by
  unfold rowBase at hb
  unfold wireWV wireWH gateWV gateWH rowBase
  split_ifs <;> constructor <;> first | rfl | omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
