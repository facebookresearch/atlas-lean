/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimTwentyFourHolds

/-! Tests for `cohnElkiesFunctionDimTwentyFour_holds`. -/

namespace MathlibExtTest.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimTwentyFourHolds

open FourierTransform MeasureTheory
open MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted

/-- The statement with all definitions unfolded. -/
example : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℝ,
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x ↦ (f x : ℂ)) 0 = 1 ∧
      (∀ x, 2 ≤ ‖x‖ → f x ≤ 0) ∧
        ∀ ξ, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re :=
  cohnElkiesFunctionDimTwentyFour_holds

/-- There is a Schwartz function with integral `1` that is nonpositive at the vector whose coordinates
all equal `1 / 2`, which has norm `√6`. -/
example : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℝ, ∫ x, f x = 1 ∧
    f (WithLp.toLp 2 fun _ ↦ 1 / 2) ≤ 0 := by
  obtain ⟨f, -, -, h1, h2, -⟩ := cohnElkiesFunctionDimTwentyFour_holds
  refine ⟨f, ?_, h2 _ ?_⟩
  · rw [Real.fourier_eq'] at h1
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  · rw [EuclideanSpace.norm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num

/-- There is a Cohn-Elkies function for the radius `2` with different values at the origin and at a
point of norm `3`. -/
example : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 24)) ℝ, IsCohnElkiesFunction 2 f ∧
    f (EuclideanSpace.single 7 3) ≠ f 0 := by
  obtain ⟨f, hf⟩ := cohnElkiesFunctionDimTwentyFour_holds
  have h := hf.2.2.2.1 (EuclideanSpace.single 7 3) (by rw [PiLp.norm_single]; norm_num)
  exact ⟨f, hf, fun h0 ↦ by rw [h0, hf.2.1] at h; norm_num at h⟩

end MathlibExtTest.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimTwentyFourHolds
