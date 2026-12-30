/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Recovery

/-!
# Tests for the emitted mesh

A single nonzero link cannot balance. In particular, even when every other link is
plain, the ladder at that link must prevent an upward drawing.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

private def singleLink : Grid := (List.replicate 8 false, [(3, 3, true, 2)])

-- The northward dual record decorates the primal edge above it, not the one to its right.
example : sizeAt singleLink (3, 4, false) = 2 ∧ sizeAt singleLink (4, 3, true) = 0 := by
  decide

-- The two rungs at the extremes of the longer ladder have opposite polarities.
example : (1, 5) ∈ template 2 ∧ (8, 4) ∈ template 2 ∧ (4, 8) ∉ template 2 := by decide

example : ¬UpwardPlanarityTestingFeasible (emit singleLink) := by
  have valid : Valid singleLink := by simp [singleLink, Valid]; grind
  intro draw
  obtain ⟨f, mag, supp, div⟩ := recover valid draw
  have nonzero := mag 3 3 true 2 (by simp [singleLink])
  have z (x y b) (h : (x, y, b) ≠ (3, 3, true)) : f x y b = 0 := by
    by_contra n
    obtain ⟨w, m⟩ := supp x y b n
    simp [singleLink] at m
    exact h (by simp [m])
  have eq := div 3 3
  simp only [z 3 3 false (by decide), z 2 3 false (by decide), z 3 2 true (by decide),
    show (3 : ℕ) ≠ 0 by decide, ite_false, Nat.reduceSub, zero_add] at eq
  omega

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
