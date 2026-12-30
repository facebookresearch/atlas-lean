/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Tile
public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import Mathlib.Tactic.NormNum

/-!
# Point sets for the geometric traveling salesman reduction

The rectangular array has two horizontal ports on each side of each tile and a
six-point component at each vertical interface, including the two boundaries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

abbrev Pt := ℕ × ℕ
abbrev Lamp := Bool × Bool
abbrev Grid := ℕ → ℕ → Lamp

def tile (s : Lamp) : List Pt :=
  [(30, 17), (36, 17), (42, 17), (48, 17)] ++
  (if s.1 then [(29, 22), (35, 22), (41, 22), (47, 22)]
   else [(28, 22), (35, 22), (41, 22), (49, 22)]) ++
  [(30, 27), (36, 27), (42, 27), (48, 27),
   (23, 32), (29, 32), (35, 32), (43, 32), (49, 32), (55, 32),
   (23, 38), (29, 38), (35, 38), (43, 38), (49, 38), (55, 38),
   (30, 43), (36, 43), (42, 43), (48, 43)] ++
  (if s.2 then [(29, 48), (35, 48), (41, 48), (47, 48)]
   else [(28, 48), (35, 48), (41, 48), (49, 48)]) ++
  [(30, 53), (36, 53), (42, 53), (48, 53)]

def token : List Pt := [(36, 0), (42, 0), (45, 5), (42, 10), (36, 10), (33, 5)]

def shift (i j : ℕ) (p : Pt) : Pt := (38 * j + p.1, 60 * i + p.2)

def cell (g : Grid) (i j k : ℕ) : Pt := shift i j ((tile (g i j)).getD k (0, 0))

def gap (i j k : ℕ) : Pt := shift i j (token.getD k (0, 0))

def bridge (x y i : ℕ) : List Pt :=
  [(x, 60 * i + 35)] ++ ((List.range 11).map fun k => (y, 60 * i + 35 + 6 * k)) ++
    [(x, 60 * i + 95)]

def rhs (m i : ℕ) : List Pt := bridge (38 * m + 22) (38 * m + 28) i

def lhs (i : ℕ) : List Pt := bridge 18 12 i

-- There are 2*n+2 rows. The closing path runs down the outside of the left bridges.
def closure (n : ℕ) : List Pt :=
  [(18, 35), (12, 35), (6, 35)] ++
    ((List.range (20 * n + 11)).map fun k => (0, 35 + 6 * k)) ++
    [(6, 120 * n + 95), (12, 120 * n + 95), (18, 120 * n + 95)]

def frame (n m : ℕ) : List Pt :=
  closure n ++ ((List.range (n + 1)).flatMap fun k => rhs m (2 * k)) ++
    ((List.range n).flatMap fun k => lhs (2 * k + 1))

def cells (n m : ℕ) (g : Grid) : List Pt :=
  (List.range (2 * n + 2)).flatMap fun i =>
    (List.range m).flatMap fun j => (tile (g i j)).map (shift i j)

def gaps (n m : ℕ) : List Pt :=
  (List.range (2 * n + 3)).flatMap fun i =>
    (List.range m).flatMap fun j => token.map (shift i j)

def board (n m : ℕ) (g : Grid) : List Pt := frame n m ++ cells n m g ++ gaps n m

def pack (p : Pt) : (ℕ × ℕ) × (ℕ × ℕ) := ((p.1, 0), (p.2, 0))

def instanceOf (n m : ℕ) (g : Grid) : GeometricTravelingSalesmanInstance :=
  ((board n m g).map pack, 6 * (board n m g).length + 2 * ((2 * n + 3) * m))

def Sat (n m : ℕ) (g : Grid) : Prop :=
  ∃ a : ℕ → Bool, ∀ j < m, ∃ i < 2 * n + 2, (if a i then (g i j).2 else (g i j).1) = true

def sq (p q : Pt) : ℕ :=
  (p.1 - q.1 + (q.1 - p.1)) ^ 2 + (p.2 - q.2 + (q.2 - p.2)) ^ 2

theorem tile_length (s : Lamp) : (tile s).length = 36 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> rfl

theorem token_length : token.length = 6 := rfl

theorem cell_eq (g : Grid) (i j k : ℕ) (hk : k < 36) :
    cell g i j k = shift i j ((tile (g i j))[k]'(by rw [tile_length]; exact hk)) := by
  simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [tile_length] :
    k < (tile (g i j)).length)]

theorem shift_sq (i j : ℕ) (p q : Pt) : sq (shift i j p) (shift i j q) = sq p q := by
  simp [sq, shift, Nat.add_sub_add_left]

theorem mem_cells {n m : ℕ} {g : Grid} {p : Pt} :
    p ∈ cells n m g ↔ ∃ i < 2 * n + 2, ∃ j < m, ∃ k < 36, cell g i j k = p := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map]
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have h : k < 36 := (tile_length _ ▸ hk : k < 36)
    exact ⟨k, h, cell_eq g i j k h⟩
  · rintro ⟨k, hk, rfl⟩
    rw [cell_eq _ _ _ _ hk]
    exact ⟨_, List.getElem_mem _, rfl⟩

theorem mem_gaps {n m : ℕ} {p : Pt} :
    p ∈ gaps n m ↔ ∃ i < 2 * n + 3, ∃ j < m, ∃ k < 6, gap i j k = p := by
  simp only [gaps, List.mem_flatMap, List.mem_range, List.mem_map]
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun j =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨k, hk, by simp [gap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]⟩
  · rintro ⟨k, hk, rfl⟩
    have h : k < token.length := hk
    exact ⟨token[k], List.getElem_mem _, by
      simp [gap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
