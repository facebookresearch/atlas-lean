/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.WeightStrings

/-! Tests for the endpoints of weight strings. -/

open WeightStrings

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [Finite ι] [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]

-- The entire weight lattice satisfies the natural-index test.
example : saturated P (lattice P) := by
  obtain ⟨closed, test, _⟩ := rules P (lattice P)
  refine test.mpr ⟨Set.Subset.rfl, fun x hx i m _ _ => ?_⟩
  simpa only [natCast_zsmul] using closed x hx i m

-- A root pairs to two with its own coroot. Both the interior and the endpoint are required.
example (S : Set M) (hS : saturated P S) (i : ι) (hi : P.root i ∈ S) :
    0 ∈ S ∧ -P.root i ∈ S := by
  have descend := ((rules P S).2.1.mp hS).2 _ hi i
  constructor
  · simpa using descend 1 le_rfl (by simp)
  · simpa [two_smul, sub_add_eq_sub_sub] using descend 2 (by decide) (by simp)

-- No step is required in a direction with negative pairing, or at zero.
example (i : ι) :
    (¬ ∃ k : ℤ, 0 < k ∧ (k : ℝ) ≤ P.coroot' i (-P.root i)) ∧
    (¬ ∃ k : ℤ, 0 < k ∧ (k : ℝ) ≤ P.coroot' i 0) := by
  have empty := (rules P (lattice P)).2.2
  exact ⟨empty _ i (by simp), empty _ i (by simp)⟩
