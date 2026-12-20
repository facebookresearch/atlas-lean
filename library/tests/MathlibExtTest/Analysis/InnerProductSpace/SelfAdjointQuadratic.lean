/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.SelfAdjointQuadratic

namespace MathlibExtTest.Analysis.InnerProductSpace.SelfAdjointQuadratic

open Module

-- x² + 1 works for every self-adjoint operator, over either scalar field.
example {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (T : End 𝕜 E) (hT : T.IsSymmetric) : IsUnit (T ^ 2 + 1) := by
  simpa using hT.isUnit_quadratic_of_discrim_neg (b := 0) (c := 1) (by norm_num)

-- At discriminant zero, x² applied to the zero operator need not be invertible.
example : ¬ IsUnit ((0 : End ℝ ℝ) ^ 2 + (0 : ℝ) • (0 : End ℝ ℝ) + (0 : ℝ) • (1 : End ℝ ℝ)) := by
  simp

-- Without self-adjointness the same polynomial x² + 1 can vanish on a complex line.
example : ∃ T : End ℂ ℂ, T ^ 2 + 1 = 0 := by
  refine ⟨Complex.I • (1 : End ℂ ℂ), LinearMap.ext fun z ↦ ?_⟩
  change Complex.I * (Complex.I * z) + z = 0
  simp [← mul_assoc]

end MathlibExtTest.Analysis.InnerProductSpace.SelfAdjointQuadratic
