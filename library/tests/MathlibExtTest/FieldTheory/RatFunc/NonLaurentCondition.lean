/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.RatFunc.NonLaurentCondition

open RatFunc

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

example (t : K) : ¬ (C t).SatisfiesNL := fun h ↦ h.1 ⟨t, rfl⟩

-- Inversion on the value recovers the Laurent polynomial X + X⁻¹.
example : ¬ SatisfiesNL ((X + X⁻¹ : RatFunc K)⁻¹) := by
  intro h
  apply h.2 0 1 1 0 (by simp)
  exact ⟨LaurentPolynomial.T 1 + LaurentPolynomial.T (-1), by simp⟩
