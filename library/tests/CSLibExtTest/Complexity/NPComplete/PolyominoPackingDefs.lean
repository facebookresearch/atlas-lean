/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolyominoPackingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PolyominoPacking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolyominoPackingInstance) :
    polyominoPackingDec (bitEncode i) = true ↔ WellFormed i ∧ PolyominoPackingFeasible i := by
  simp [polyominoPackingDec, bitDecode_bitEncode]

/-- A quarter turn sends `(1, 0)` to `(0, 1)`. -/
example : rot (toLattice (1, 0)) = toLattice (0, 1) := by
  funext j; fin_cases j <;> rfl

/-- Placing with one quarter turn and the translation `(2, 0)` sends `(1, 0)` to `(2, 1)`. -/
example : place 1 (toLattice (2, 0)) (toLattice (1, 0)) = toLattice (2, 1) := by
  funext j; fin_cases j <;> rfl

/-- The cells of the monomino `[(0, 0)]`. -/
private theorem mono_cells : pieceCells [(0, 0)] = {toLattice (0, 0)} := by
  simp [pieceCells]

/-- A single cell is a polyomino. -/
private theorem mono_isPolycube : isPolycubeCells 2 (pieceCells [(0, 0)]) := by
  rw [mono_cells]
  refine ⟨Finset.singleton_nonempty _, fun x hx y hy => ?_⟩
  rw [Finset.mem_singleton] at hx hy
  subst hx hy
  exact .refl

/-- With no turn and no translation a cell stays put. -/
private theorem place_zero (x : latticeCell 2) : place 0 (toLattice (0, 0)) x = x := by
  funext j; fin_cases j <;> simp [place, toLattice]

/-- A lattice cell of the `1 × 1` box is the origin. -/
private theorem inBox_one_one (y : latticeCell 2) (h : InBox 1 1 y) : y = toLattice (0, 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  funext j; fin_cases j <;> simp [toLattice] <;> omega

/-- The monomino exactly fills the `1 × 1` box: accepted. -/
example : polyominoPackingDec (bitEncode ((1, 1, [[(0, 0)]]) : PolyominoPackingInstance)) =
    true := by
  have hw : WellFormed ((1, 1, [[(0, 0)]]) : PolyominoPackingInstance) := by
    refine ⟨by decide, by decide, by simp, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, mono_isPolycube⟩
  have hf : PolyominoPackingFeasible ((1, 1, [[(0, 0)]]) : PolyominoPackingInstance) := by
    refine ⟨fun _ => 0, fun _ => toLattice (0, 0), fun j x hx => ?_, fun j j' x hx x' hx' h => ?_,
      fun y hy => ⟨⟨0, by decide⟩, toLattice (0, 0), ?_, ?_⟩⟩
    · rw [Fin.fin_one_eq_zero j] at hx ⊢
      change x ∈ pieceCells [(0, 0)] at hx
      rw [mono_cells, Finset.mem_singleton] at hx
      subst hx
      rw [place_zero]
      exact ⟨by simp [toLattice], by simp [toLattice], by simp [toLattice], by simp [toLattice]⟩
    · rw [place_zero, place_zero] at h
      have := j.2; have := j'.2
      exact ⟨Fin.ext (by simp only [List.length_singleton] at *; omega), h⟩
    · change _ ∈ pieceCells [(0, 0)]
      rw [mono_cells]; exact Finset.mem_singleton_self _
    · rw [place_zero, inBox_one_one y hy]
  simp [polyominoPackingDec, bitDecode_bitEncode, hw, hf]

/-- One monomino cannot fill the `1 × 2` box: both cells would be the image of its one cell. -/
private theorem mono_in_two_infeasible :
    ¬ PolyominoPackingFeasible ((1, 2, [[(0, 0)]]) : PolyominoPackingInstance) := by
  rintro ⟨k, t, -, -, hcov⟩
  have only : ∀ j : Fin 1, ∀ x ∈ pieceCells [[(0, 0)]][j], x = toLattice (0, 0) := by
    intro j x hx
    rw [Fin.fin_one_eq_zero j] at hx
    change x ∈ pieceCells [(0, 0)] at hx
    rwa [mono_cells, Finset.mem_singleton] at hx
  obtain ⟨j, x, hx, h0⟩ := hcov (toLattice (0, 0))
    ⟨by simp [toLattice], by simp [toLattice], by simp [toLattice], by simp [toLattice]⟩
  obtain ⟨j', x', hx', h1⟩ := hcov (toLattice (0, 1))
    ⟨by simp [toLattice], by simp [toLattice], by simp [toLattice], by simp [toLattice]⟩
  rw [only j x hx, Fin.fin_one_eq_zero j] at h0
  rw [only j' x' hx', Fin.fin_one_eq_zero j', h0] at h1
  have := congrFun h1 1
  simp [toLattice] at this

/-- The decision problem rejects the well-formed instance of one monomino in a `1 × 2` box. -/
example : WellFormed ((1, 2, [[(0, 0)]]) : PolyominoPackingInstance) ∧
    polyominoPackingDec (bitEncode ((1, 2, [[(0, 0)]]) : PolyominoPackingInstance)) = false := by
  refine ⟨⟨by decide, by decide, by simp, fun p hp => ?_⟩,
    by simp [polyominoPackingDec, bitDecode_bitEncode, mono_in_two_infeasible]⟩
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨by decide, mono_isPolycube⟩

/-- A piece listing a cell twice is malformed, though its cell set is the monomino. -/
example : pieceCells [(0, 0), (0, 0)] = pieceCells [(0, 0)] ∧
    ¬ WellFormed ((1, 1, [[(0, 0), (0, 0)]]) : PolyominoPackingInstance) := by
  refine ⟨by simp [pieceCells], fun h => ?_⟩
  exact absurd (h.2.2.2 _ (List.mem_singleton_self _)).1 (by decide)

/-- An empty piece is malformed: a polyomino has a cell. -/
example : ¬ WellFormed ((1, 1, [[]]) : PolyominoPackingInstance) := fun h =>
  absurd (h.2.2.2 _ (List.mem_singleton_self _)).2.1 (by simp [pieceCells])

/-- An instance with no pieces is malformed. -/
example : ¬ WellFormed ((1, 1, []) : PolyominoPackingInstance) := fun h => h.2.2.1 rfl

/-- The box must have positive width and height. -/
example : ¬ WellFormed ((0, 1, [[(0, 0)]]) : PolyominoPackingInstance) ∧
    ¬ WellFormed ((1, 0, [[(0, 0)]]) : PolyominoPackingInstance) :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : polyominoPackingDec [true] = false := by
  have h : bitDecode (α := PolyominoPackingInstance) [true] = none := rfl
  simp [polyominoPackingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolyominoPacking
