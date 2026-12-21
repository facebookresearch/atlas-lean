/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ExpanderWalkFourthMoment
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open scoped BigOperators

-- From either vertex, the two labels lead once to each vertex.
private def averaging : RotationMap Bool Bool := ⟨Prod.swap, fun _ ↦ rfl⟩

private theorem step_average (f : Bool → ℝ) (v : Bool) :
    averaging.normalizedWalk f v = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]; rfl

private theorem lambda_zero : averaging.walkLambda = 0 := by
  apply le_antisymm _ averaging.walkLambda_mem_unitInterval.1
  apply walkLambda_le_of_bound
  refine ⟨le_rfl, fun f hf ↦ ?_⟩
  simp_rw [step_average, hf]
  simp

-- At spectral parameter zero the equal-time bound forces the fourth moment to vanish.
example (f : Bool → ℝ) (hf : (𝔼 i, f i) = 0) (t : ℕ) (ht : 0 < t) :
    (𝔼 v, ((averaging.normalizedWalk^[2 * t] f) v) ^ 4) = 0 := by
  apply le_antisymm _ (Finset.expect_nonneg fun _ _ ↦ by positivity)
  have h := ((averaging.expanderWalk_fourth_moment f).2 hf).2 t
  simpa [lambda_zero, show 2 * t ≠ 0 by omega] using h

-- Fourth-moment contraction does not require centering: test on a nonconstant positive function.
example : (𝔼 v, (averaging.normalizedWalk (fun b ↦ if b then 3 else 1) v) ^ 4) ≤ 41 := by
  have h := (averaging.expanderWalk_fourth_moment (fun b ↦ if b then 3 else 1)).1
  convert h using 1
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num

-- Time zero remains the identity even when there are no edge labels.
example (G : RotationMap Bool Empty) (f : Bool → ℝ) (hf : (𝔼 i, f i) = 0) :
    (𝔼 v, f v ^ 4) ≤ 2 * (𝔼 v, f v ^ 4) := by
  simpa using ((G.expanderWalk_fourth_moment f).2 hf).2 0
