/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RectangleSides
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Disjointness of the rectangular faces

At each lattice site count the vertices and the interiors of edges
through it, choosing the orientation with the northeast quadrant on
the left. This equals the sum of northeast claims on the boundaries.
Subtracting the signed crossings preserves the sum by edge pairing.
Each face then contributes at most its exterior indicator.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

/-- Contribution of a vertex to the number of objects at a site. -/
def vertexHit (p : Placement) (z : ℤ × ℤ) (v : ℕ) : ℤ := if z = p v then 1 else 0

open Classical in
/-- Count the interior of an edge in the orientation with the
northeast quadrant to its left. -/
def edgeHit (p : Placement) (z : ℤ × ℤ) (e : Dart) : ℤ :=
  if (e.dir = 0 ∨ e.dir = 3) ∧ Between (p e.src) (p e.dst) z e.dir then 1 else 0

/-- A placement respecting every prescribed direction, with at most one
contribution per site from vertices and the interiors of east or south darts. -/
structure Grid (V : Finset ℕ) (E : Multiset Dart) (p : Placement) : Prop where
  /-- Each directed edge has the specified heading. -/
  fits : ∀ e ∈ E, Fits p e
  /-- Each site contributes at most one, counting the interiors of
  east and south edges and all vertices. -/
  bound : ∀ z, (V.val.map (vertexHit p z)).sum + (E.map (edgeHit p z)).sum ≤ 1

variable {V : Finset ℕ} {F : Multiset (List Step)} {p : Placement}

private def corner (p : Placement) (z : ℤ × ℤ) (q : ℕ × Fin 4) : ℤ :=
  if q.2 = 0 then vertexHit p z q.1 else 0

private def ray (p : Placement) (z : ℤ × ℤ) (e : Dart) : ℤ :=
  crossing z (p e.src) (p e.dst)

private theorem corners_eq (h : Disk V F) (p : Placement) (z : ℤ × ℤ) :
    ((steps F).map fun a => (a.sectors.map (corner p z)).sum).sum =
      (V.val.map (vertexHit p z)).sum := by
  have he := congrArg (fun s : Multiset (ℕ × Fin 4) => (s.map (corner p z)).sum) h.cover
  simp only [Multiset.map_bind, Multiset.sum_bind] at he
  rw [he]
  simp [quadrants, corner]

private theorem corner_step (a : Step) (p : Placement) (z : ℤ × ℤ) :
    (a.sectors.map (corner p z)).sum =
      if z = p a.edge.src ∧ (a.edge.dir = 0 ∨ a.edge.dir = 3 ∧ a.turn ≠ 1 ∨
        a.edge.dir = 2 ∧ a.turn < 0) then 1 else 0 := by
  rcases a with ⟨j, u, i, v⟩
  have hx : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have ht := (Step.mk j ⟨u, i, v⟩).turn_le
  rw [Step.sectors]
  specialize hx i
  rcases hx with rfl | rfl | rfl | rfl <;> split_ifs <;>
    norm_num [corner, vertexHit, Fin.reduceFinMk] at * <;> grind

private theorem contribution (a : Step) (p : Placement) (z : ℤ × ℤ) :
    weight p z a =
      (a.sectors.map (corner p z)).sum + edgeHit p z a.edge - ray p z a.edge := by
  rw [corner_step]
  have hn : z = p a.edge.src → ¬Between (p a.edge.src) (p a.edge.dst) z a.edge.dir := by
    rintro rfl h
    have := h.1
    generalize a.edge.dir = i at this
    fin_cases i <;> simp [Goes] at this
  unfold weight excess Claims edgeHit ray
  grind

private theorem ray_sum (h : Disk V F) (hf : ∀ e ∈ sides F, Fits p e) (z : ℤ × ℤ) :
    ((darts F).map (ray p z)).sum = 0 := by
  have he : ((darts F).map (ray p z)).sum =
      ((darts F).map fun e => -ray p z e).sum := by
    conv => lhs; rw [← h.paired, Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro e he
    exact (neg_eq_iff_eq_neg.mp (crossing_rev z (hf e (Multiset.mem_toFinset.mpr he))).symm)
  rw [Multiset.sum_map_neg] at he
  omega

/-- Coordinates respecting every heading of a rectangularized disk
give a grid with at most one contribution to each lattice site. -/
theorem Disk.grid (h : Disk V F) (hr : Rectangular F) (hf : ∀ e ∈ sides F, Fits p e) :
    Grid V (darts F) p := by
  refine ⟨fun e he => hf e (Multiset.mem_toFinset.mpr he), fun z => ?_⟩
  have hle : ((steps F).map (weight p z)).sum ≤ 1 := by
    rw [steps, Multiset.map_bind, Multiset.sum_bind, ← Nat.cast_one (R := ℤ),
      ← h.exterior, Nat.cast_multiset_sum, Multiset.map_map]
    apply Multiset.sum_map_le_sum_map
    intro l hl
    rw [Multiset.map_coe, Multiset.sum_coe]
    exact (h.face _ hl).weight_le (fun d hd => hf _ (side_of_step hl hd)) (hr l hl) z
  rw [show weight p z = _ from funext (fun a => contribution a p z),
    Multiset.sum_map_sub, Multiset.sum_map_add, corners_eq h] at hle
  have hz := ray_sum h hf z
  simp only [darts, Multiset.map_map, Function.comp_def] at hz ⊢
  rwa [hz, sub_zero] at hle

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
