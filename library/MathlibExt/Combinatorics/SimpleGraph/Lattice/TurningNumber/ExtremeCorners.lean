/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkVertices
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.TurnCount

/-!
# Extreme corners of a closed walk without right turns

For a closed lattice walk with only straight steps and left turns, this file locates a
north-then-west corner on the top row (at its rightmost vertex) and a south-then-east corner on
the bottom row, and describes the neighbours of a north-then-west corner.

## Main definitions

* `StatMech.Onsager.UmlaufsatzStrip.TopRowContiguous`: the vertices of the walk on its top row
  form a contiguous horizontal segment.

## Main results

* `StatMech.Onsager.UmlaufsatzStrip.ymax_NW_corner`: a north-then-west corner at the rightmost
  vertex of the top row.
* `StatMech.Onsager.UmlaufsatzStrip.ymin_SE_corner`: a south-then-east corner on the bottom row.
-/

@[expose] public section

namespace StatMech.Onsager.UmlaufsatzStrip

open Finset
open StatMech.Onsager.BaseCase
open StatMech.Onsager.NoDoubleWind
open StatMech.Onsager.NoDoubleWind2

variable {n : ℕ} [NeZero n]

/-- Compare a lattice step from `p` in direction `a` by the key `(y, x)` in lexicographic order.
  If the step does not increase the key, it goes west or south (`a = 2 ∨ a = 3`). If it does not
  decrease the key, it goes east or north (`a = 0 ∨ a = 1`). -/
private lemma stepOf_directions_of_lex_le {p : ℤ × ℤ} {a : Fin 4} :
    (toLex (((p + stepOf a).2, (p + stepOf a).1) : ℤ ×ₗ ℤ) ≤ toLex ((p.2, p.1) : ℤ ×ₗ ℤ) →
      a = 2 ∨ a = 3) ∧
    (toLex ((p.2, p.1) : ℤ ×ₗ ℤ) ≤ toLex (((p + stepOf a).2, (p + stepOf a).1) : ℤ ×ₗ ℤ) →
      a = 0 ∨ a = 1) := by
  fin_cases a <;> simp [Prod.Lex.toLex_le_toLex, stepOf]

/-- A closed walk without right turns has a north-then-west corner at the rightmost of its highest
  vertices. -/
theorem ymax_NW_corner (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0)
    (hreflexfree : ∀ i : Fin n, d (i + 1) - d i = 0 ∨ d (i + 1) - d i = 1) :
    ∃ M : Fin n, d (M - 1) = 1 ∧ d M = 2 ∧
      (∀ j : Fin n, (pos d j).2 ≤ (pos d M).2) ∧
      (∀ j : Fin n, (pos d j).2 = (pos d M).2 → (pos d j).1 ≤ (pos d M).1) := by
  obtain ⟨M, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => toLex (((pos d k).2, (pos d k).1) : ℤ ×ₗ ℤ)) ⟨(0 : Fin n), Finset.mem_univ _⟩
  have hout : d M = 2 ∨ d M = 3 := (stepOf_directions_of_lex_le (p := pos d M)).1 (by
    rw [← pos_succ d hclosed M]; exact hmax _ (Finset.mem_univ _))
  have hin : d (M - 1) = 0 ∨ d (M - 1) = 1 :=
    (stepOf_directions_of_lex_le (p := pos d (M - 1))).2 (by
      rw [← pos_pred d hclosed M]; exact hmax _ (Finset.mem_univ _))
  have hrf := hreflexfree (M - 1)
  rw [sub_add_cancel] at hrf
  obtain ⟨h1, h2⟩ : d (M - 1) = 1 ∧ d M = 2 := by
    revert hrf hin hout; generalize d (M - 1) = a; generalize d M = b; decide +revert
  refine ⟨M, h1, h2, ?_, ?_⟩
  · intro j
    have hle := Prod.Lex.toLex_le_toLex.1 (hmax j (Finset.mem_univ _))
    omega
  · intro j hj
    have hle := Prod.Lex.toLex_le_toLex.1 (hmax j (Finset.mem_univ _))
    omega

/-- A closed walk without right turns has a south-then-east corner at one of its lowest vertices. -/
theorem ymin_SE_corner (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0)
    (hreflexfree : ∀ i : Fin n, d (i + 1) - d i = 0 ∨ d (i + 1) - d i = 1) :
    ∃ m : Fin n, d (m - 1) = 3 ∧ d m = 0 ∧
      (∀ j : Fin n, (pos d m).2 ≤ (pos d j).2) := by
  obtain ⟨m, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun k => toLex (((pos d k).2, (pos d k).1) : ℤ ×ₗ ℤ)) ⟨(0 : Fin n), Finset.mem_univ _⟩
  have hout : d m = 0 ∨ d m = 1 := (stepOf_directions_of_lex_le (p := pos d m)).2 (by
    rw [← pos_succ d hclosed m]; exact hmin _ (Finset.mem_univ _))
  have hin : d (m - 1) = 2 ∨ d (m - 1) = 3 :=
    (stepOf_directions_of_lex_le (p := pos d (m - 1))).1 (by
      rw [← pos_pred d hclosed m]; exact hmin _ (Finset.mem_univ _))
  have hrf := hreflexfree (m - 1)
  rw [sub_add_cancel] at hrf
  obtain ⟨h3, h0⟩ : d (m - 1) = 3 ∧ d m = 0 := by
    revert hrf hin hout; generalize d (m - 1) = a; generalize d m = b; decide +revert
  refine ⟨m, h3, h0, ?_⟩
  · intro j
    have hle := Prod.Lex.toLex_le_toLex.1 (hmin j (Finset.mem_univ _))
    omega

/-- At a north-then-west corner `M`, the previous vertex is just below and the next vertex just to
  the left. -/
theorem nw_corner_neighbours (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    {M : Fin n} (hin : d (M - 1) = 1) (hout : d M = 2) :
    pos d (M - 1) = pos d M + (0, -1) ∧ pos d (M + 1) = pos d M + (-1, 0) := by
  constructor
  · have h := pos_pred d hclosed M
    rw [hin] at h
    have hstep : stepOf (1 : Fin 4) = (0, 1) := rfl
    rw [hstep] at h
    rw [h]; ext <;> simp
  · have h := pos_succ d hclosed M
    rw [hout] at h
    have hstep : stepOf (2 : Fin 4) = (-1, 0) := rfl
    rw [hstep] at h; exact h

/-- In a simple walk, distinct indices `i ≠ j` have distinct successor vertices
`pos d (i + 1) ≠ pos d (j + 1)` (in particular, distinct north-then-west corners sit at distinct
vertices). -/
theorem nw_corners_distinct_pos (d : Fin n → Fin 4) (hsimple : Function.Injective (pos d))
    {i j : Fin n} (hij : i ≠ j) :
    pos d (i + 1) ≠ pos d (j + 1) := by
  intro h
  exact hij (add_right_cancel (hsimple h))

/-- The vertices of the walk at its maximal height cover every lattice point between any two of
  them, i.e. the top row of the walk is a contiguous horizontal segment. -/
def TopRowContiguous (d : Fin n → Fin 4) : Prop :=
  ∃ M : Fin n, (∀ j : Fin n, (pos d j).2 ≤ (pos d M).2) ∧
    ∀ a b : Fin n, (pos d a).2 = (pos d M).2 → (pos d b).2 = (pos d M).2 →
      ∀ x : ℤ, (pos d a).1 ≤ x → x ≤ (pos d b).1 →
        ∃ c : Fin n, pos d c = (x, (pos d M).2)

end StatMech.Onsager.UmlaufsatzStrip
