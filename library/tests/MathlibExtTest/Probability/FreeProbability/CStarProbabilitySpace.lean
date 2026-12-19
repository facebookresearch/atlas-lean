/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreeProbability.CStarProbabilitySpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Tests for $C^*$-probability spaces

The complex numbers with the identity functional form a $C^*$-probability space; the zero
functional on them is positive but not a state. For the order of positive elements of a
$C^*$-algebra, positivity on the elements `star b * b` is positivity on all nonnegative elements.
-/

namespace MathlibExtTest.Probability.FreeProbability.CStarProbabilitySpace

open scoped ComplexOrder
open MathlibExt.Probability.FreeProbability

/-- `(ℂ, id)` is a $C^*$-probability space: `star b * b = |b|²` is a nonnegative real. -/
example : IsCStarProbabilitySpace (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
  ⟨fun b => star_mul_self_nonneg b, rfl⟩

/-- The zero functional on `ℂ` is not a state, as its value at `1` is `0`. -/
example : ¬ IsCStarProbabilitySpace (0 : ℂ →ₗ[ℂ] ℂ) := by
  simp [IsCStarProbabilitySpace]

/-- With the order of positive elements of a $C^*$-algebra, `(A, φ)` is a $C^*$-probability space
exactly when `φ` takes nonnegative values on nonnegative elements and `φ 1 = 1`. -/
example {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₗ[ℂ] ℂ) :
    IsCStarProbabilitySpace φ ↔ (∀ a : A, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1 := by
  refine and_congr_left' ⟨fun h a ha => ?_, fun h b => h _ (star_mul_self_nonneg b)⟩
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  exact h b

end MathlibExtTest.Probability.FreeProbability.CStarProbabilitySpace
