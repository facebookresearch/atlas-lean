/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.EdgeUnique
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellBridge
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.Orientation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.RingNF

/-!
# Straight steps carry no corner weight

At a vertex where a simple closed walk goes straight, two of the four surrounding cells are inside
the walk, so the vertex has corner weight `0` for the interior.

## Main results

* `StatMech.Onsager.StraightCorner.cornerWeight_straight`.
-/

@[expose] public section

namespace StatMech.Onsager.StraightCorner

open Finset StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind StatMech.Onsager.WalkCrossing
  StatMech.Onsager.JordanParity StatMech.Onsager.RayFlipV StatMech.Onsager.RayFlipH
  StatMech.Onsager.EdgeUnique StatMech.Onsager.CellCount StatMech.Onsager.CellEuler
  StatMech.Onsager.InteriorCells StatMech.Onsager.WalkCellBridge StatMech.Onsager.Orientation

variable {n : ℕ} [NeZero n]

/-- A horizontal direction is not vertical. -/
theorem not_isVert_of_isHoriz {w : Fin 4} (h : isHorizEdge w) : ¬ isVertEdge w := by
  rcases h with h | h <;> rw [h] <;> decide

/-- A vertical direction is not horizontal. -/
theorem not_isHoriz_of_isVert {w : Fin 4} (h : isVertEdge w) : ¬ isHorizEdge w := by
  rcases h with h | h <;> rw [h] <;> decide

/-- An even corner count has weight `0`. -/
theorem cornerWeight_eq_zero_of_two_dvd
    (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (v : ℤ × ℤ)
    (hdvd : 2 ∣ cornerCount (interiorCells d hclosed) v) :
    cornerWeight (cornerCount (interiorCells d hclosed) v) = 0 := by
  have hne1 : cornerCount (interiorCells d hclosed) v ≠ 1 := by omega
  have hne3 : cornerCount (interiorCells d hclosed) v ≠ 3 := by omega
  unfold cornerWeight
  rw [ite_eq_right hne1, ite_eq_right hne3]; ring

/-- For a walk of nonzero length, if the walk goes straight at `pos d (i + 1)`, i.e.
`d (i + 1) = d i`, and the vertex map `pos d` is injective, then no step `k` with a different
direction `d k ≠ d i` starts or ends at `pos d (i + 1)`. -/
private theorem pos_ne_of_dir_ne (d : Fin n → Fin 4) (hsimple : Function.Injective (pos d))
    {i k : Fin n} (hstraight : d (i + 1) = d i) (hk : d k ≠ d i) :
    pos d k ≠ pos d (i + 1) ∧ pos d (k + 1) ≠ pos d (i + 1) :=
  ⟨fun h => hk (by rw [hsimple h, hstraight]), fun h => hk (by rw [add_right_cancel (hsimple h)])⟩

/-- A vertex where the walk continues horizontally has weight `0`. -/
theorem cornerWeight_straight_horiz (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (i : Fin n)
    (hstraight : d (i + 1) = d i) (hh : isHorizEdge (d i)) :
    cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) = 0 := by
  set vx := (pos d (i + 1)).1 with hvx
  set vy := (pos d (i + 1)).2 with hvy
  have hpe : pos d (i + 1) = (vx, vy) := Prod.ext hvx.symm hvy.symm
  have hstr : ∀ b, (b = vy ∨ b = vy - 1) → ∀ k : Fin n, isVertEdge (d k) →
      (pos d k).1 = (vx - 1) + 1 →
      ¬ (min ((pos d k).2) ((pos d (k + 1)).2) ≤ b ∧ b < max ((pos d k).2) ((pos d (k + 1)).2)) := by
    intro b hb k hvk hxk ⟨hmn, hmx⟩
    obtain ⟨h0, h1⟩ :=
      pos_ne_of_dir_ne d hsimple hstraight (fun h => not_isVert_of_isHoriz hh (h ▸ hvk))
    have hxc := vert_x_const d hclosed k hvk
    have hy := vert_y_step d hclosed k hvk
    by_cases hyk : (pos d k).2 = vy
    · exact h0 (by rw [hpe, Prod.ext_iff]; exact ⟨by omega, hyk⟩)
    · exact h1 (by rw [hpe, Prod.ext_iff]; exact ⟨by rw [hxc]; omega, by omega⟩)
  have hNW := rayParity_hstep d hclosed (vx - 1) vy (hstr vy (Or.inl rfl))
  have hSW := rayParity_hstep d hclosed (vx - 1) (vy - 1) (hstr (vy - 1) (Or.inr rfl))
  rw [sub_add_cancel] at hNW hSW
  apply cornerWeight_eq_zero_of_two_dvd d hclosed (pos d (i + 1))
  have hcount := cornerCount_interior_eq d hclosed vx vy
  rw [← hpe, hNW, hSW] at hcount
  omega

/-- A vertex where the walk continues vertically has weight `0`. -/
theorem cornerWeight_straight_vert (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (i : Fin n)
    (hstraight : d (i + 1) = d i) (hv : isVertEdge (d i)) :
    cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) = 0 := by
  set vx := (pos d (i + 1)).1 with hvx
  set vy := (pos d (i + 1)).2 with hvy
  have hpe : pos d (i + 1) = (vx, vy) := Prod.ext hvx.symm hvy.symm
  have hstr : ∀ a, (a = vx ∨ a = vx - 1) → ∀ k : Fin n, isHorizEdge (d k) →
      min ((pos d k).1) ((pos d (k + 1)).1) = a → (pos d k).2 ≠ (vy - 1) + 1 := by
    intro a ha k hhk hmk hyk
    obtain ⟨h0, h1⟩ :=
      pos_ne_of_dir_ne d hsimple hstraight (fun h => not_isHoriz_of_isVert hv (h ▸ hhk))
    have hyc := horiz_y_const d hclosed k hhk
    have hx := horiz_x_step d hclosed k hhk
    by_cases hxk : (pos d k).1 = vx
    · exact h0 (by rw [hpe, Prod.ext_iff]; exact ⟨hxk, by omega⟩)
    · exact h1 (by rw [hpe, Prod.ext_iff]; exact ⟨by omega, by rw [hyc]; omega⟩)
  have hSE := rayParity_vstep d vx (vy - 1) (hstr vx (Or.inl rfl))
  have hSW := rayParity_vstep d (vx - 1) (vy - 1) (hstr (vx - 1) (Or.inr rfl))
  rw [sub_add_cancel] at hSE hSW
  apply cornerWeight_eq_zero_of_two_dvd d hclosed (pos d (i + 1))
  have hcount := cornerCount_interior_eq d hclosed vx vy
  rw [← hpe, hSE, hSW] at hcount
  omega

/-- A vertex where a simple closed walk goes straight has corner weight `0` for the interior. -/
theorem cornerWeight_straight (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (i : Fin n) (hstraight : d (i + 1) = d i) :
    cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1))) = 0 := by
  rcases (show isHorizEdge (d i) ∨ isVertEdge (d i) from by
    rcases stepOf_coords (d i) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp only [isHorizEdge, isVertEdge, h] <;> tauto) with hh | hv
  · exact cornerWeight_straight_horiz d hclosed hsimple i hstraight hh
  · exact cornerWeight_straight_vert d hclosed hsimple i hstraight hv

end StatMech.Onsager.StraightCorner
