/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.JordanParity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring.RingNF

/-!
# Ray parity across a vertical step

The ray parities of the horizontally adjacent cells `(a, b)` and `(a + 1, b)` differ by the parity
of the number of vertical walk steps on their common side; in particular, they differ exactly when
an odd number of steps separate them.

## Main definitions

* `StatMech.Onsager.RayFlipH.straddleSet`: the vertical steps on the segment between cells
  `(a, b)` and `(a + 1, b)`.

## Main results

* `StatMech.Onsager.RayFlipH.rayParity_hstep_gen`: the parity difference equals the size of
  `straddleSet` mod `2`.
* `StatMech.Onsager.RayFlipH.rayParity_hflip`: an odd number of separating steps flips the parity.
-/

@[expose] public section

namespace StatMech.Onsager.RayFlipH

open Finset StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind StatMech.Onsager.WalkCrossing
  StatMech.Onsager.JordanParity

variable {n : ℕ} [NeZero n]

/-- The vertical steps of the walk on the segment `{a + 1} × [b, b + 1]` separating the cells `(a,
  b)` and `(a + 1, b)`. -/
def straddleSet (d : Fin n → Fin 4) (a b : ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun k : Fin n =>
    isVertEdge (d k) ∧ (pos d k).1 = a + 1 ∧
      min ((pos d k).2) ((pos d (k + 1)).2) ≤ b ∧ b < max ((pos d k).2) ((pos d (k + 1)).2))

/-- The upward crossing counts of cells `(a, b)` and `(a + 1, b)` plus the number of steps between
  them is even. -/
theorem upCross_hstep_gen (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (a b : ℤ) :
    upCross d a b + upCross d (a + 1) b + (straddleSet d a b).card
      = 2 * (Finset.univ.filter (fun k : Fin n =>
          ¬ ((pos d k).1 = a + 1 ∧ b + 1 ≤ (pos d k).2) ∧
            ((pos d (k + 1)).1 = a + 1 ∧ b + 1 ≤ (pos d (k + 1)).2))).card := by
  -- As many steps end as start on the half-line `{a + 1} × [b + 1, ∞)`.
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin n))
    fun k => if (pos d k).1 = a + 1 ∧ b + 1 ≤ (pos d k).2 then 1 else 0
  refine Nat.add_right_cancel ((congrArg _ hshift.symm).trans ?_)
  simp only [upCross, straddleSet, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    Equiv.coe_addRight]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx := fst_step d hclosed k
  have hy := snd_step d hclosed k
  rcases stepOf_coords (d k) with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ <;>
    grind [isHorizEdge, isVertEdge]

/-- The ray parities of cells `(a, b)` and `(a + 1, b)` add up to the number of separating vertical
  steps mod `2`. -/
theorem rayParity_hstep_gen (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (a b : ℤ) :
    rayParity d a b + rayParity d (a + 1) b = ((straddleSet d a b).card : ZMod 2) := by
  have hsum := upCross_hstep_gen d hclosed a b
  have hcast := congrArg (fun m : ℕ => (m : ZMod 2)) hsum
  push_cast at hcast
  have h20 : (2 : ZMod 2) = 0 := by decide
  have hz : (upCross d a b : ZMod 2) + (upCross d (a + 1) b : ZMod 2)
      + ((straddleSet d a b).card : ZMod 2) = 0 := by
    rw [hcast, h20]; ring
  rw [rayParity, rayParity, eq_neg_of_add_eq_zero_left hz]
  exact CharTwo.neg_eq _

/-- An odd number of vertical steps between cells `(a, b)` and `(a + 1, b)` flips the ray parity. -/
theorem rayParity_hflip (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (a b : ℤ)
    (hodd : (straddleSet d a b).card % 2 = 1) :
    rayParity d a b = rayParity d (a + 1) b + 1 := by
  have hstr : ((straddleSet d a b).card : ZMod 2) = 1 := by
    have h2 : (straddleSet d a b).card = 2 * ((straddleSet d a b).card / 2) + 1 := by omega
    rw [h2]; push_cast; rw [show (2 : ZMod 2) = 0 from by decide]; ring
  have hsum := rayParity_hstep_gen d hclosed a b
  rw [hstr] at hsum
  rw [eq_sub_of_add_eq hsum, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

end StatMech.Onsager.RayFlipH
