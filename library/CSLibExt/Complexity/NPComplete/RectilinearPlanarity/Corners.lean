/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LatticeUmlaufsatz
import Mathlib.Tactic.FinCases

/-!
# Turns at lattice junctions

For a simple closed unit walk of length at least three without
reversals, the left cell parity is constant. The two cells flanking
each step have different parities. If the unused rays at a vertex
lead to sites off the walk of the same parity, that parity determines
the turn.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager StatMech.Onsager.BaseCase
open StatMech.Onsager.GeneralUmlaufsatz

open StatMech.Onsager.NoDoubleWind StatMech.Onsager.JordanParity
open StatMech.Onsager.Orientation StatMech.Onsager.WalkCellBridge
open StatMech.Onsager.RayFlipH StatMech.Onsager.RayFlipV StatMech.Onsager.EdgeUnique

variable {n : ℕ} [NeZero n] {d : Fin n → Fin 4}

/-- Parity of the cell whose southwest vertex is the given lattice site. -/
def siteParity (d : Fin n → Fin 4) (p : ℤ × ℤ) : ZMod 2 := rayParity d p.1 p.2

private theorem off_cell (hc : ∑ i, stepOf (d i) = 0) {p : ℤ × ℤ}
    (hp : ∀ i, pos d i ≠ p) (b : Fin 4) :
    siteParity d (leftCell b p) = siteParity d p := by
  obtain ⟨h₁, h₂, h₃⟩ := rayParity_const_of_not_vertex d hc p.1 p.2 hp
  fin_cases b
  · rfl
  · exact h₁
  · exact h₃
  · exact h₂

/-- If a unit ray ends at a site off a closed lattice walk, the two
quadrants bordering the ray at its start both have the parity of the
cell northeast of its endpoint, by `rayParity_const_of_not_vertex`. -/
theorem parity_at_ray (hc : ∑ i, stepOf (d i) = 0) (p : ℤ × ℤ) (q : Fin 4)
    (hp : ∀ i, pos d i ≠ p + stepOf q) :
    siteParity d (leftCell q p) = siteParity d (p + stepOf q) ∧
    siteParity d (leftCell (q - 1) p) = siteParity d (p + stepOf q) := by
  have h₁ : leftCell q p = leftCell (q + 1) (p + stepOf q) := by
    fin_cases q <;> simp [leftCell, stepOf, Prod.ext_iff] <;> omega
  have h₂ : leftCell (q - 1) p = leftCell (q + 2) (p + stepOf q) := by
    fin_cases q <;>
      simp [show (-1 : Fin 4) = 3 by decide, leftCell, stepOf, Prod.ext_iff] <;> omega
  rw [h₁, h₂]
  exact ⟨off_cell hc hp _, off_cell hc hp _⟩

/-- Along a sequence of unit steps with both endpoints of each step
off a closed lattice walk, the northeast cell parity is unchanged. -/
theorem parity_along_path (hc : ∑ i, stepOf (d i) = 0) {p r : ℤ × ℤ}
    (h : Relation.ReflTransGen (fun x y =>
      (∀ i, pos d i ≠ x) ∧ (∀ i, pos d i ≠ y) ∧ ∃ q, x + stepOf q = y) p r) :
    siteParity d p = siteParity d r := by
  induction h with
  | refl => rfl
  | @tail x y _ h ih =>
    obtain ⟨hx, hy, q, rfl⟩ := h
    exact ih.trans ((off_cell hc hx q).symm.trans (parity_at_ray hc x q hy).1)

/-- For a simple closed unit lattice walk of length at least three,
the cell clockwise of any outgoing step and the cell on its left have
different parities, by `rayParity_hflip` and `rayParity_vflip`. -/
theorem parity_across_step (hc : ∑ i, stepOf (d i) = 0)
    (hs : Function.Injective (pos d)) (hn : 3 ≤ n) (k : Fin n) :
    siteParity d (leftCell (d k - 1) (pos d k)) ≠ leftParity d k := by
  have hV (a b : ℤ) (h : k ∈ midSet d a b) : rayParity d a (b - 1) ≠ rayParity d a b := by
    have e := rayParity_vflip d a (b - 1) (by
      rw [sub_add_cancel]
      exact midSet_card_odd_of_mem d hc hs hn a b k h)
    rw [sub_add_cancel] at e
    exact e.trans_ne (by simp)
  have hH (a b : ℤ) (h : k ∈ straddleSet d (a - 1) b) :
      rayParity d (a - 1) b ≠ rayParity d a b := by
    have e := rayParity_hflip d hc (a - 1) b
      (straddleSet_card_odd_of_mem d hc hs hn _ _ k h)
    rw [sub_add_cancel] at e
    exact e.trans_ne (by simp)
  unfold leftParity siteParity
  have ht := pos_succ d hc k
  generalize he : d k = b at ht ⊢
  fin_cases b
  · refine hV (pos d k).1 (pos d k).2 ?_
    simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [WalkCrossing.isHorizEdge, he, ht, stepOf]
  · refine (hH (pos d k).1 (pos d k).2 ?_).symm
    simp [straddleSet, WalkCrossing.isVertEdge, he, ht, stepOf]
  · refine (hV ((pos d k).1 - 1) (pos d k).2 ?_).symm
    simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [WalkCrossing.isHorizEdge, he, ht, stepOf]
    omega
  · refine hH (pos d k).1 ((pos d k).2 - 1) ?_
    simp [straddleSet, WalkCrossing.isVertEdge, he, ht, stepOf]

/-- At any junction of a simple closed lattice walk of length at least
three without reversals, suppose that the unit neighbors in all directions
except the backward and forward rays are off the walk and have the same
northeast cell parity `p`. The quarter turn is right when `p` is the
walk's left parity and left otherwise, by `leftParity_const_general`. -/
theorem junction_turn (hc : ∑ i, stepOf (d i) = 0) (hs : Function.Injective (pos d))
    (hn : 3 ≤ n) (hu : ∀ i, d (i + 1) ≠ d i + 2) (i : Fin n) (p : ZMod 2)
    (h : ∀ q, q ≠ d i + 2 → q ≠ d (i + 1) →
      (∀ k, pos d k ≠ pos d (i + 1) + stepOf q) ∧
        siteParity d (pos d (i + 1) + stepOf q) = p) :
    ons_turnPow (d i) (d (i + 1)) = if p = leftParity d 0 then -1 else 1 := by
  let b := d (i + 1)
  rw [← leftParity_const_general d hc hs hn hu (i + 1)]
  split
  next he =>
    have key : ∀ a b : Fin 4, b - 1 = a + 2 → ons_turnPow a b = -1 := by decide
    apply key (d i) b
    by_contra hne
    obtain ⟨ho, hp⟩ := h (b - 1) hne ((by decide : ∀ a : Fin 4, a - 1 ≠ a) b)
    exact parity_across_step hc hs hn _ ((parity_at_ray hc _ _ ho).1.trans (hp.trans he))
  next he =>
    have key : ∀ a b : Fin 4, b + 1 = a + 2 → ons_turnPow a b = 1 := by decide
    apply key (d i) b
    by_contra hne
    obtain ⟨ho, hp⟩ := h (b + 1) hne (add_ne_left.mpr one_ne_zero)
    have hb := (parity_at_ray hc _ _ ho).2.trans hp
    rw [add_sub_cancel_right] at hb
    exact he hb.symm

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
