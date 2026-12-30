/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Network
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.ProdSigma

/-!
# Placing the rectangular array in the first quadrant

Row indices increase downward and columns increase to the right. A common translation places the
cells inside the positive square of side twice the margin. For a rectangular, aligned sheet,
matching port activity makes the charges cancel along the rows and columns, giving a balanced
placement.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Diagram Logic

/-- Row and column numbers in that order. -/
abbrev Index := ℕ × ℕ

/-- The column and the negated row as integer lattice coordinates. -/
def loc (ij : Index) : Site := (ij.2, -(ij.1 : ℤ))

/-- The common translation distance, `300 * (w + h + 1)` for width `w` and height `h`. -/
def margin (w h : ℕ) := 300 * (w + h + 1)

/-- Translate to the index anchor shifted by `m` along both axes. -/
def atIndex (m : ℕ) (ij : Index) : Frame := shift (((m, m) : Site) + anchor (loc ij))

/-- Row and column pairs in the rectangle of height `h` and width `w`, in row order. -/
def indices (w h : ℕ) : List Index := List.range h ×ˢ List.range w

/-- The unit plan of the gate at the given index, with a blank gate outside the sheet. -/
def cell (A : Sheet) (ij : Index) := unitPlan (gate A ij.1 ij.2)

/-- Move the pieces of one gate to its anchor with common margin `m`. -/
def localPlan (A : Sheet) (m : ℕ) (ij : Index) := (cell A ij).map (atIndex m ij).carry

/-- Concatenate the translated plans of the first `w` columns of each row, using blank gates for
missing entries. -/
def draw (w : ℕ) (A : Sheet) :=
  (indices w A.length).flatMap (localPlan A (margin w A.length))

variable {w m : ℕ} {A : Sheet} {ij kl : Index} {p q : Site}

/-- A pair belongs to the index rectangle exactly when its row is below `h` and its column below
`w`. -/
theorem mem_indices {h : ℕ} : ij ∈ indices w h ↔ ij.1 < h ∧ ij.2 < w := by
  cases ij
  simp only [indices, List.mem_product, List.mem_range]

/-- With a common margin, a cell's east midpoint coincides with its right neighbor's west
midpoint. -/
theorem touching_right (m i j : ℕ) :
    (atIndex m (i, j)).atSite Emid = (atIndex m (i, j+1)).atSite Wmid := by
  simp only [atIndex, shift, Frame.atSite, Prod.add_def, loc, anchor, Emid, Wmid,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  omega

/-- With a common margin, a cell's south midpoint coincides with the next row's north midpoint
in the same column. -/
theorem touching_down (m i j : ℕ) :
    (atIndex m (i, j)).atSite Smid = (atIndex m (i+1, j)).atSite Nmid := by
  simp only [atIndex, shift, Frame.atSite, Prod.add_def, loc, anchor, Smid, Nmid,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  omega

/-- If two sites in the local region coincide after placement with the same margin, their
placement indices are equal. -/
theorem uniquely_placed (hp : region p) (hq : region q)
    (he : (atIndex m ij).atSite p = (atIndex m kl).atSite q) : ij = kl := by
  have hv : anchor (loc ij) + p = anchor (loc kl) + q := by
    simpa only [atIndex, shift, Frame.atSite, Bool.false_eq_true, ↓reduceIte, add_assoc,
      add_right_inj] using he
  have h := same_origin hp hq hv
  simp only [loc, Prod.mk.injEq] at h
  apply Prod.ext <;> omega

/-- Listing all cells of a translated plan gives the original cell list mapped through the frame
at that index. -/
theorem local_sites (A : Sheet) (m : ℕ) (ij : Index) :
    (localPlan A m ij).flatMap Piece.cells =
      ((cell A ij).flatMap Piece.cells).map (atIndex m ij).atSite :=
  Frame.carry_sites _ _

private theorem unit_bounds (t : Gate) :
    ((unitPlan t).flatMap Piece.cells).Nodup ∧
      ∀ z ∈ (unitPlan t).flatMap Piece.cells, region z := by
  obtain ⟨F, hf, hb, _⟩ := (unit_spec t).upper _ (ports_mem t)
  rw [← hf]
  exact ⟨hb.closed.1, hb.contains⟩

private theorem disjoint_sites (w : ℕ) (A : Sheet) : ((draw w A).flatMap Piece.cells).Nodup := by
  rw [draw, List.flatMap_assoc, List.nodup_flatMap]
  constructor
  · intro z _
    rw [local_sites]
    exact (unit_bounds _).1.map (atIndex _ _).inj
  · have nd : (indices w A.length).Nodup := List.nodup_range.product List.nodup_range
    apply nd.pairwise_of_forall_ne
    intro i _ j _ hij
    change List.Disjoint ((localPlan A _ i).flatMap Piece.cells)
      ((localPlan A _ j).flatMap Piece.cells)
    rw [local_sites, local_sites]
    intro z hi hj
    obtain ⟨p, hp, h₁⟩ := List.mem_map.mp hi
    obtain ⟨q, hq, h₂⟩ := List.mem_map.mp hj
    exact hij (uniquely_placed ((unit_bounds _).2 _ hp) ((unit_bounds _).2 _ hq) (h₁.trans h₂.symm))

/-- Both coordinates of every cell drawn at width `w` are positive and at most twice the margin
computed from `w` and the sheet height. -/
theorem interior (w : ℕ) (A : Sheet) : ∀ z ∈ (draw w A).flatMap Piece.cells,
    0 < z.1 ∧ z.1 ≤ (↑(2 * margin w A.length : ℕ) : ℤ) ∧
    0 < z.2 ∧ z.2 ≤ (↑(2 * margin w A.length : ℕ) : ℤ) := by
  intro z hz
  rw [draw, List.flatMap_assoc] at hz
  obtain ⟨ij, hij, hm⟩ := List.mem_flatMap.mp hz
  rw [local_sites] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  have hi := mem_indices.mp hij
  have hr := (unit_bounds _).2 p hp
  unfold region at hr
  simp only [atIndex, shift, Frame.atSite, loc, Prod.add_def, anchor, margin,
    Bool.false_eq_true, ↓reduceIte]
  omega

private theorem flux_sum (w : ℕ) (A : Sheet) (s : Signal) :
    flux s (draw w A) = ∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range w,
      flux s (localPlan A (margin w A.length) (i, j)) := by
  let f := localPlan A (margin w A.length)
  have hs (is : List Index) : flux s (is.flatMap f) = (is.map fun z => flux s (f z)).sum := by
    induction is with
    | nil => rfl
    | cons z zs ih => rw [List.flatMap_cons, flux_append, ih, List.map_cons, List.sum_cons]
  have nd : (indices w A.length).Nodup := List.nodup_range.product List.nodup_range
  have he : (indices w A.length).toFinset = Finset.range A.length ×ˢ Finset.range w := by
    ext z
    rw [List.mem_toFinset, mem_indices, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  rw [draw, hs, ← List.sum_toFinset _ nd, he, Finset.sum_product]

private theorem balance (h : Rect w A) (ha : Aligned A) : Balanced (draw w A) := by
  apply balanced_of_flux
  intro s
  let d := margin w A.length
  let val (i j : ℕ) := s ∘ (atIndex d (i, j)).atSite
  let u (i j : ℕ) := bill (val i j) Wmid (Flat A i j).w
  let v (i j : ℕ) := bill (val i j) Nmid (Flat A i j).n
  have he (i j : ℕ) : bill (val i j) Emid (Flat A i j).e = u i (j+1) := by
    simp only [u, bill, val, ha.horiz, Function.comp_apply, touching_right]
  have hs (i j : ℕ) : bill (val i j) Smid (Flat A i j).s = v (i+1) j := by
    simp only [v, bill, val, ha.vert, Function.comp_apply, touching_down]
  have hc (i j : ℕ) : flux s (localPlan A d (i, j)) =
      (u i j - u i (j+1)) + (v (i+1) j - v i j) := by
    rw [localPlan, Frame.carry_flux]
    change flux (val i j) (unitPlan (gate A i j)) = _
    rw [(unit_spec _).price _ _ (flat_perm A i j), net, he, hs]
    unfold u v
    omega
  have hrow (i : ℕ) : ∑ j ∈ Finset.range w, (u i j - u i (j+1)) = 0 := by
    rw [Finset.sum_range_sub']
    have hl := ha.west i
    have hr := outside h (flat_perm A) (i := i) (j := w) (.inr le_rfl)
    simp [u, hl, hr, silent, bill]
  have hcol (j : ℕ) : ∑ i ∈ Finset.range A.length, (v (i+1) j - v i j) = 0 := by
    rw [Finset.sum_range_sub (fun i => v i j)]
    have ht := ha.north j
    have hb := outside h (flat_perm A) (i := A.length) (j := j) (.inl le_rfl)
    simp [v, ht, hb, silent, bill]
  rw [flux_sum]
  change (∑ i ∈ Finset.range A.length, ∑ j ∈ Finset.range w, flux s (localPlan A d (i, j))) = 0
  simp only [hc, Finset.sum_add_distrib, hrow, zero_add]
  rw [Finset.sum_comm]
  simp only [hcol, Finset.sum_const_zero]

/-- If the sheet is rectangular of width `w` and aligned, its drawing satisfies all placement
conditions on a board of side twice the margin. -/
theorem placed (h : Rect w A) (ha : Aligned A) : Placed (2 * margin w A.length) (draw w A) := by
  refine ⟨by unfold margin; omega, ?_, balance h ha, disjoint_sites w A, interior w A⟩
  intro b hb
  obtain ⟨ij, _, hm⟩ := List.mem_flatMap.mp hb
  have hplan : Legal (localPlan A (margin w A.length) ij) := by
    rw [Legal, localPlan, List.forall_mem_map]
    exact (unit_spec (gate A ij.1 ij.2)).legal
  exact hplan b hm

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
