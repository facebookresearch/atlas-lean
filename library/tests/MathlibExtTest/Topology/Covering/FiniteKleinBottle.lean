/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FiniteKleinBottle
import Mathlib.Tactic

noncomputable section

open KleinSheets

namespace FiniteKleinBottleTest

-- The Klein bottle glide grid has twelve marked index-six subgroups but seven unmarked classes.
example : Nat.card (AtDegree 6) = 12 ∧ Nat.card (Unmarked 6) = 7 := by
  rw [based_count, unbased_count]; decide

example : Nat.card {q : Unmarked 6 // classHeight 6 q % 2 = 0} = 3 ∧
    Nat.card {q : Unmarked 6 // classHeight 6 q % 2 ≠ 0} = 4 := by
  rw [height_count 6 (fun m ↦ m % 2 = 0), height_count 6 (fun m ↦ m % 2 ≠ 0)]; decide

private def triple : Code := ⟨3, 1, 0⟩
private def skew : Code := ⟨3, 2, 2⟩
private def reflected : Code := ⟨3, 2, 1⟩
private def oddThree : Code := ⟨6, 1, 3⟩
private def oddOne : Code := ⟨6, 1, 1⟩
private def oddZero : Code := ⟨6, 1, 0⟩

-- At even height, the two distinct marked twists 1 and 2 represent the same unmarked cover.
example : Equivalent skew reflected ∧ ¬ BasedModel (projection (subgroup skew))
    (markAt (subgroup skew) 1) reflected := by
  rw [equivalent_iff, model_based_iff]; constructor
  · decide
  · intro h; exact (by decide : (2 : ℕ) ≠ 1) (congrArg (fun c : Code ↦ c.r.val) h)

-- At odd height conjugation translates by two: opposite signs alone do not identify 1 and 3 mod 6.
example : Equivalent oddOne oddThree ∧ ¬ Equivalent oddOne oddZero := by
  rw [equivalent_iff, equivalent_iff]; decide

-- Being homeomorphic is not the same as being equivalent over the base.
example : Nonempty (Space (subgroup oddOne) ≃ₜ Space (subgroup oddZero)) ∧
    ¬ Equivalent oddOne oddZero := by
  refine ⟨⟨(kleinSource oddOne (by decide)).trans (kleinSource oddZero (by decide)).symm⟩, ?_⟩
  rw [equivalent_iff]; decide

-- Explicit maps in plane coordinates: horizontal tripling, and the six-sheet sheared torus.
example (z : ℝ × ℝ) :
    kleinSource triple (by decide) (point (subgroup triple) (3 * z.1, z.2)) = topPoint z := by
  simpa [triple] using klein_point triple (by decide) z

example (z : ℝ × ℝ) :
    torusSource skew (by decide) (point (subgroup skew) (3 * z.1 + 2 * z.2, 2 * z.2)) =
      ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle)) := by
  simpa [skew] using torus_point skew (by decide) z

example (b : Bottle) : Nat.card (projection (subgroup triple) ⁻¹' {b}) = 3 ∧
    Nat.card (projection (subgroup skew) ⁻¹' {b}) = 6 ∧ ¬ Regular triple ∧ ¬ Regular skew := by
  rw [all_fibers, all_fibers, regular_iff, regular_iff]; decide

-- An even-height self-opposite twist can instead be regular; odd height d=2 is also regular.
example : Regular ⟨4, 2, 2⟩ ∧ Regular ⟨2, 3, 1⟩ := by rw [regular_iff, regular_iff]; decide

end FiniteKleinBottleTest
