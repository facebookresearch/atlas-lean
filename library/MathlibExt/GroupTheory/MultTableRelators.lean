/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The relators of the multiplication table of a group

The relators that the multiplication table of a group gives, as words in the free group on its
elements, and the fact that each of them is trivial in the group.

Source: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 2, Example 2.11 (p. 37).
-/

@[expose] public section

namespace MathlibExt.GroupTheory

universe u

/-- **The relators of the multiplication table.** For a group `G`, the set of the words
`FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹` in the free group on `G`, for all `a`, `b`
and `c` in `G` with `a * b = c`. -/
def multTableRelators (G : Type u) [Group G] : Set (FreeGroup G) :=
  { w | ∃ a b c : G, a * b = c ∧
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹ }

/-- **The relators of the multiplication table are trivial in the group.** For a group `G`, the
homomorphism from the free group on `G` to `G` that sends each generator `g` to `g` sends every
relator of the multiplication table to `1`. -/
theorem multTableRelators_vanish (G : Type u) [Group G] (r : FreeGroup G)
    (hr : r ∈ multTableRelators G) : FreeGroup.lift (id : G → G) r = 1 := by
  simp only [multTableRelators, Set.mem_ofPred_eq] at hr
  obtain ⟨a, b, c, hab, rfl⟩ := hr
  simp [FreeGroup.lift_apply_of, hab]

end MathlibExt.GroupTheory
