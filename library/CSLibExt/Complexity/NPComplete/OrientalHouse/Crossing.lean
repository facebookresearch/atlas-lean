/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Patch
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Tiles

/-!
# Orthogonal layouts of the instruction layers

Use five lane positions, 24 units apart. A copy introduces a new lane
on the right of its input; the lanes to its right move right, from last
to first. A NAND deletes a lane; the following lanes move left, from
first to last. The three ternary constraints form a row with two internal
connections. The third shared signal runs below them to a three-way fork.
Every instruction occupies 32 rows between consecutive horizontal seams.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

open Tile Logic

/-- The horizontal coordinate of a lane. -/
def lane (k : ℕ) : ℤ := 12 + 24 * (k : ℤ)

/-- Carry lane `i` straight down or shift to lane `j` at row `y`. -/
def carry (i j : ℕ) (y : ℤ) : List Tile.Run :=
  if i = j then runs [(lane i, 0), (lane i, 32)]
  else runs [(lane i, 0), (lane i, y), (lane j, y), (lane j, 32)]

/-- The copy fork with one new output lane. -/
def fork (j : ℕ) : List Tile.Run :=
  let x := lane j
  runs [(x, 0), (x, 8), (x, 32)] ++
    runs [(x, 8), (x + 8, 8), (x + 8, 24), (x + 24, 24), (x + 24, 32)]

/-- The three ternary nodes lie at `(x+10,8)`, `(x+12,8)` and `(x+14,8)`.
The free middle input ends at row 6, and the shared output forks at row 10. -/
def triple (j : ℕ) : List Tile.Run :=
  let x := lane j
  runs [(x, 0), (x, 3), (x + 10, 3), (x + 10, 8)] ++
  runs [(x + 24, 0), (x + 24, 3), (x + 14, 3), (x + 14, 8)] ++
  runs [(x + 12, 6), (x + 12, 8)] ++
  runs [(x + 10, 8), (x + 12, 8), (x + 14, 8)] ++
  runs [(x + 10, 8), (x + 9, 8), (x + 9, 10), (x + 12, 10),
    (x + 15, 10), (x + 15, 8), (x + 14, 8)] ++
  runs [(x + 12, 10), (x + 12, 14), (x, 14), (x, 32)]

/-- One layer, with a straight pass as the padding instruction. -/
def layer (k : ℕ) : Option Op → List Tile.Run
  | none => (List.range k).flatMap fun i => carry i i 0
  | some (.dup j) => (List.range k).flatMap fun i =>
      if i = j then fork j else if i < j then carry i i 0 else carry i (i + 1) (20 - 2 * (i : ℤ))
  | some (.nand j) => (List.range k).flatMap fun i =>
      if i = j then triple j else if i = j + 1 then [] else if i < j then carry i i 0
      else carry i (i - 1) (16 + 2 * (i : ℤ))

/-- Legal lane accesses. -/
def legal (k : ℕ) : Option Op → Bool
  | none => 1 ≤ k && k ≤ 5
  | some (.dup j) => j < k && k < 5
  | some (.nand j) => j + 1 < k && k ≤ 5

/-- Width at the bottom of the layer. -/
def width (k : ℕ) : Option Op → ℕ
  | none => k
  | some (.dup _) => k + 1
  | some (.nand _) => k - 1

/-- Check that the endpoints on row `y` are exactly its live lanes, each once,
and that no run lies along that row. -/
def rim (rs : List Tile.Run) (y : ℤ) (k : ℕ) : Bool :=
  let xs := (rs.flatMap fun r => [r.a, r.b]).filter (fun p => p.2 == y)
  let ps := (List.range k).map fun j => (lane j, y)
  xs.all (fun x => ps.contains x) && ps.all (fun p => xs.contains p) && xs.length == k &&
    rs.all fun r => !(r.a.2 == y && r.b.2 == y)

/-- Run separation and the exact seams, with empty side margins. -/
def fitsLayer (k : ℕ) (op : Option Op) :=
  let rs := layer k op
  Tile.Run.simple rs && rim rs 0 k && rim rs 32 (width k op) && rs.all fun r =>
    decide (12 ≤ r.box.lo.1 ∧ r.box.hi.1 ≤ 108 ∧ 0 ≤ r.box.lo.2 ∧ r.box.hi.2 ≤ 32)

theorem fits_layer {k : ℕ} {op : Option Op} (h : legal k op) : fitsLayer k op := by
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have ok : ∀ a : Fin 6, legal a.val none → fitsLayer a.val none := by decide +kernel
    exact ok ⟨k, by simp [legal] at h; omega⟩ h
  · have ok : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        fitsLayer a.val (some (.dup b.val)) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have ok : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        fitsLayer a.val (some (.nand b.val)) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h

/-- The sequence of instructions together with their input widths. -/
def stack : ℕ → List Op → List (ℕ × Option Op)
  | _, [] => []
  | k, op :: more => (k, some op) :: stack (width k (some op)) more

/-- Pad the three programs to the same height with straight passes. -/
def layers (mask : Option Bool) :=
  let ops := stack 2 (program mask)
  ops ++ List.replicate (32 - ops.length) (2, none)

/-- The actual programs fit 32 layers, with matching interfaces throughout. -/
theorem layers_ok (mask : Option Bool) :
    (layers mask).length = 32 ∧ (layers mask).head?.map Prod.fst = some 2 ∧
    (layers mask).getLast?.map (fun p => width p.1 p.2) = some 2 ∧
    (∀ z ∈ layers mask, legal z.1 z.2 = true) ∧
    (layers mask).IsChain (fun z t => width z.1 z.2 = t.1) := by
  rcases mask with _ | (_ | _) <;> decide +kernel

/-- Outside the stack, the two west/north inputs run to the top and the
south/east outputs run from the bottom. The stack spans rows 32 to 1056. -/
def leads : List Tile.Run :=
  runs [(0, 544), (4, 544), (4, 4), (12, 4), (12, 32)] ++
  runs [(64, 0), (64, 8), (36, 8), (36, 32)] ++
  runs [(12, 1056), (12, 1080), (64, 1080), (64, 1087)] ++
  runs [(36, 1056), (36, 1072), (120, 1072), (120, 544), (127, 544)]

/-- The leads have no crossings and avoid the open band occupied by the layers. -/
theorem leads_ok : Tile.Run.simple leads ∧
    ∀ r ∈ leads, 0 ≤ r.box.lo.1 ∧ r.box.hi.1 ≤ 127 ∧ 0 ≤ r.box.lo.2 ∧ r.box.hi.2 ≤ 1087 ∧
      (r.box.hi.1 < 12 ∨ 108 < r.box.lo.1 ∨ r.box.hi.2 ≤ 32 ∨ 1056 ≤ r.box.lo.2) := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
