/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.JordanParity
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.InsidePropagation
import Lean.Elab.Tactic.Omega

/-!
# The cell at the top corner is inside

For a simple closed walk without right turns, the cell diagonally below-left of the north-then-west
corner at the lexicographically largest vertex is inside the walk (its ray parity is `1`).

## Main results

* `StatMech.Onsager.InsideConnected.lexmax_corner_cell_inside`.
-/

@[expose] public section

namespace StatMech.Onsager.InsideConnected
open Finset StatMech.Onsager.BaseCase StatMech.Onsager.WalkCrossing
  StatMech.Onsager.NoDoubleWind StatMech.Onsager.NoDoubleWind2 StatMech.Onsager.JordanParity
  StatMech.Onsager.InsideClimb
variable {n : ℕ} [NeZero n]

/-- A simple closed walk without right turns has a north-then-west corner `M` whose below-left cell
  `((pos d M).1 - 1, (pos d M).2 - 1)` has ray parity `1`. -/
theorem lexmax_corner_cell_inside
    (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d))
    (hreflexfree : ∀ i : Fin n, d (i + 1) - d i = 0 ∨ d (i + 1) - d i = 1) :
    ∃ M : Fin n, d (M - 1) = 1 ∧ d M = 2 ∧
      rayParity d ((pos d M).1 - 1) ((pos d M).2 - 1) = 1 := by
  obtain ⟨M, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => toLex (pos d k)) ⟨(0 : Fin n), Finset.mem_univ _⟩
  have hsucc := pos_succ d hclosed M
  have hpred := pos_pred d hclosed M
  -- No vertex sits one step east or one step north of the lex-largest vertex `M`.
  have hnot_east_north : ∀ j : Fin n,
      pos d j = pos d M + (1, 0) ∨ pos d j = pos d M + (0, 1) → False := by
    intro j hj
    refine absurd (hmax j (Finset.mem_univ _)) (not_le.2 ?_)
    rcases hj with hj | hj <;> rw [hj] <;> apply Prod.Lex.lt_iff.2
    · left; simp
    · right; simp
  have hout : d M = 2 ∨ d M = 3 := by
    have hcases := stepOf_coords (d M)
    by_contra hcon
    rw [not_or] at hcon
    rcases hcases with ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩
    · exact hnot_east_north (M + 1) (Or.inl (by rw [hsucc, hs]))
    · exact hnot_east_north (M + 1) (Or.inr (by rw [hsucc, hs]))
    · exact hcon.1 he
    · exact hcon.2 he
  have hin : d (M - 1) = 0 ∨ d (M - 1) = 1 := by
    have hcases := stepOf_coords (d (M - 1))
    by_contra hcon
    rw [not_or] at hcon
    rcases hcases with ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩
    · exact hcon.1 he
    · exact hcon.2 he
    · exact hnot_east_north (M - 1) (Or.inl (by rw [hpred, hs]; ext <;> simp))
    · exact hnot_east_north (M - 1) (Or.inr (by rw [hpred, hs]; ext <;> simp))
  have hrf := hreflexfree (M - 1)
  rw [sub_add_cancel] at hrf
  have hcorner : d (M - 1) = 1 ∧ d M = 2 := by
    rcases hin with h0 | h1
    · exfalso
      rcases hout with h2 | h3
      · rw [h0, h2] at hrf; rcases hrf with h | h <;> revert h <;> decide
      · rw [h0, h3] at hrf; rcases hrf with h | h <;> revert h <;> decide
    · rcases hout with h2 | h3
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1, h3] at hrf; rcases hrf with h | h <;> revert h <;> decide
  obtain ⟨hInc, hW⟩ := hcorner
  refine ⟨M, hInc, hW, ?_⟩
  have hMx : (pos d (M + 1)).1 = (pos d M).1 - 1 := by
    rw [fst_step d hclosed M, hW]; simp [stepOf]; omega
  -- Since `pos d` is injective and `M` is lexicographically maximal, any vertex in the column
  -- of `M` at least as high as `M` has index `M`.
  have hcol_eq : ∀ j : Fin n,
      (pos d j).1 = (pos d M).1 → (pos d M).2 ≤ (pos d j).2 → j = M := by
    intro j hjx hjy
    have hyle := (Prod.Lex.toLex_le_toLex'.mp (hmax j (Finset.mem_univ _))).2 hjx
    exact hsimple (Prod.ext hjx (le_antisymm hyle hjy))
  have hset : (Finset.univ.filter
      (fun k : Fin n => isHorizEdge (d k) ∧
        min ((pos d k).1) ((pos d (k + 1)).1) = (pos d M).1 - 1 ∧
        (pos d M).2 - 1 < (pos d k).2)) = {M} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr hW, by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨-, hhoriz, hmin, hgt⟩ := hk
      have hky : (pos d (k + 1)).2 = (pos d k).2 := horiz_y_const d hclosed k hhoriz
      rcases hhoriz with hE | hW'
      · have hkx : (pos d (k + 1)).1 = (pos d k).1 + 1 := by
          rw [fst_step d hclosed k, hE]; simp [stepOf]
        have hkx0 : (pos d k).1 = (pos d M).1 - 1 := by omega
        have hkx1 : (pos d (k + 1)).1 = (pos d M).1 := by omega
        have hkM : k = M - 1 := eq_sub_of_add_eq (hcol_eq (k + 1) hkx1 (by omega))
        rw [hkM] at hE; rw [hInc] at hE
        exact absurd hE (by decide)
      · have hkx : (pos d (k + 1)).1 = (pos d k).1 - 1 := by
          rw [fst_step d hclosed k, hW']; simp [stepOf]; omega
        have hkx0 : (pos d k).1 = (pos d M).1 := by omega
        exact hcol_eq k hkx0 (by omega)
  unfold rayParity upCross
  rw [hset]
  simp

end StatMech.Onsager.InsideConnected
