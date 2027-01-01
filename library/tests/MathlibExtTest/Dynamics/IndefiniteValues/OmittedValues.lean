/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.OmittedValues

/-! # A fixed pencil and an interval avoiding zero -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : ¬ ∀ b : ℝ, 0 ≤ b → Omits 1 (pull (pencil b) 1) := by
  simpa using not_omits_ray (σ := 1) (τ := 1) one_ne_zero one_ne_zero (g := 1) (by simp)

example : ∃ τ : ℝ, τ ≠ 0 ∧ Omits τ 0 := by
  apply omits_of_not_dense
  have h : (Set.range fun z : Z3 => quadForm 0 (realCol z)) ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨z, rfl⟩
    simp [quadForm]
  intro hd
  have := closure_minimal h isClosed_singleton (hd 1)
  exact one_ne_zero this

end MathlibExt.Dynamics.IndefiniteValues
