/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.BranchAndBoundAlignmentBounds

/-! # Boundary cases for the FOGSAA fitness estimates and pruning rules -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Alignment.BranchAndBoundAlignmentBoundsTest

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment
open FOGSAA Cslib.Bioinformatics.Alignment.BranchAndBoundAlignmentBounds

private def ordinary : Scores := ⟨3, -1, -2⟩
private def costlyMismatch : Scores := ⟨3, -7, -2⟩
private def twoGaps : Alignment Bool := [(some false, none), (none, some true)]
private def diagonal : Alignment Bool := [(some false, some true)]
private def lastMatch : Alignment Bool := [(some true, some true)]

-- One match, one mismatch, two gap columns; both score defects are nonzero.
example :
    let a := lastMatch ++ diagonal ++ twoGaps
    pairedColumns a = 2 ∧ matchingColumns a = 1 ∧
      future ordinary.matchScore ordinary.gap 3 3 - score ordinary a = 11 ∧
      score ordinary a - future ordinary.mismatch ordinary.gap 3 3 = 1 := by decide

-- Upper and lower coordinates for a parent, a match, a mismatch, a shrinking gap, and a
-- widening gap, respectively. Either side can supply the longer suffix.
example :
    fitness ordinary 0 2 1 = (1, -3) ∧ fitness ordinary 3 1 0 = (1, 1) ∧
    fitness ordinary (-1) 1 0 = (-3, -3) ∧ fitness ordinary (-2) 1 1 = (1, -3) ∧
    fitness ordinary (-2) 2 0 = (-6, -6) ∧ fitness ordinary (-2) 0 2 = (-6, -6) := by decide

-- A legal gap and a diagonal match can tie for best upper estimate at the same parent.
private def start : Node Bool := ⟨[], [true, false], [true]⟩

example (k : Node Bool) (hk : k ∈ start.children) :
    k.upper ordinary ≤ (extend start ((some true, none), [false], [true])).upper ordinary :=
  ((preferred_iff_preserves_and_maximizes ordinary (by decide) (by decide) start
    ((some true, none), [false], [true]) (by simp [start, moves])).mp (by decide)).2 k hk

-- With no shorter side a gap widens the difference. The lower coordinate can increase.
example : fitness costlyMismatch 0 1 1 = (3, -7) ∧
    fitness costlyMismatch (-2) 1 0 = (-4, -4) ∧
    NeedlemanWunsch.nwTab costlyMismatch.subst costlyMismatch.gap [false] [true] = -4 := by decide

-- At equal remaining lengths a costly mismatch ranks below a widening gap.
example (p : ℤ) (k : ℕ) :
    (fitness costlyMismatch (p + costlyMismatch.subst false true) k k).1 ≤
      (fitness costlyMismatch (p + costlyMismatch.gap) k (k + 1)).1 :=
  (equal_length_mismatch_children costlyMismatch false true (by decide) p k).2.2.mpr (by decide)

-- The search improves the mismatch seed and returns a valid alignment with the table score.
example : IsAlignment (align costlyMismatch [false] [true]) [false] [true] ∧
    score costlyMismatch (align costlyMismatch [false] [true]) = -4 ∧
    score costlyMismatch (seed [false] [true]) = -7 := by
  obtain ⟨valid, tab, _⟩ := align_correct costlyMismatch (by decide) (by decide) [false] [true]
  exact ⟨valid, tab.trans (by decide), by decide⟩

-- Two gaps violate the universal lower bound, even though the seed meets it.
example : IsAlignment twoGaps [false] [true] ∧
    score ordinary twoGaps < future ordinary.mismatch ordinary.gap 1 1 ∧
    future ordinary.mismatch ordinary.gap 1 1 = score ordinary (seed [false] [true]) := by
  exact ⟨by simp [twoGaps, IsAlignment], by decide, by decide⟩

-- Equality at the threshold includes every path, not just an optimal one.
example (xs ys : List Bool) (a : Alignment Bool) (ha : IsAlignment a xs ys) :
    future (-4) (-2) xs.length ys.length ≤ score ⟨3, -4, -2⟩ a :=
  ((lower_le_every_score_iff (α := Bool) ⟨3, -4, -2⟩).2 (by decide)) xs ys a ha

-- The two-gap prefix loses to a diagonal mismatch at the same cell, even with a matching tail.
example : score ordinary (twoGaps ++ lastMatch) <
    nwScore ordinary.subst ordinary.gap [false, true] [true, true] := by
  exact (dominated_completion_lt_nwScore ordinary (p := twoGaps) (q := diagonal)
    (px := [false]) (py := [true]) (xs := [true]) (ys := [true]) (a := lastMatch)
    (by simp [twoGaps, IsAlignment]) (by simp [diagonal, IsAlignment])
    (by simp [lastMatch, IsAlignment]) (by decide)).2

-- An empty suffix forces a gap: the two bounds and the table coincide, also after a prefix.
example :
    let t := fitness ordinary (score ordinary lastMatch) 0 1
    IsAlignment (lastMatch ++ seed [] [false]) [true] [true, false] ∧
      t.1 = 1 ∧ t.2 = 1 ∧ score ordinary lastMatch +
        NeedlemanWunsch.nwTab ordinary.subst ordinary.gap [] [false] = 1 := by
  have h := completion_bounds ordinary (p := lastMatch) (px := [true]) (py := [true])
    (by simp [lastMatch, IsAlignment]) [] [false] (by decide) (by decide)
  exact ⟨h.1, by decide, by decide, by decide⟩

-- The upper bound ties the incumbent exactly; the retained alignment still attains the optimum.
example : score ordinary lastMatch = nwScore ordinary.subst ordinary.gap [true] [true] := by
  have h := incumbent_pruning ordinary (p := []) (a := lastMatch) (best := lastMatch)
    (px := []) (py := []) (xs := [true]) (ys := [true]) (by decide) (by decide)
    (by simp [lastMatch, IsAlignment]) (by simp [lastMatch, IsAlignment]) (by decide)
  exact h.2 (by decide)

-- The page-level theorem packages the child-count guarantee with the exact search result.
example : start.children.length ≤ 3 ∧
    IsAlignment (align ordinary [false] [true]) [false] [true] ∧
    score ordinary (align ordinary [false] [true]) =
      nwScore ordinary.subst ordinary.gap [false] [true] := by
  have h := fitness_bounds_and_safe_pruning ordinary (by decide) (by decide) (by decide)
    [false] [true]
  exact ⟨h.2.1 start, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end Cslib.Bioinformatics.Alignment.BranchAndBoundAlignmentBoundsTest
