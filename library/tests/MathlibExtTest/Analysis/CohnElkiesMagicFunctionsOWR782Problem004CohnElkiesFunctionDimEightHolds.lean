/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimEightHolds

/-! Tests for `cohnElkiesFunctionDimEight_holds`. -/

namespace MathlibExtTest.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimEightHolds

open FourierTransform
open MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted

/-- The function takes the value `1` at the origin and is nonpositive at a point on the sphere of
radius `√2` and at a point of norm `2`, and takes equal values at two points of norm `2`. -/
example : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℝ, f 0 = 1 ∧
    f (EuclideanSpace.single 0 (Real.sqrt 2)) ≤ 0 ∧ f (EuclideanSpace.single 0 2) ≤ 0 ∧
    f (EuclideanSpace.single 0 2) = f (EuclideanSpace.single 1 (-2)) := by
  obtain ⟨f, hrad, h0, -, hneg, -⟩ := cohnElkiesFunctionDimEight_holds
  refine ⟨f, h0, hneg _ ?_, hneg _ ?_, hrad _ _ ?_⟩
  · rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_two]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [PiLp.norm_single, PiLp.norm_single, norm_neg]

/-- The Fourier transform is `1` at the origin and real and nonnegative at a nonzero frequency. -/
example : ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℝ, 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
    ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (fun x => (f x : ℂ)) (EuclideanSpace.single 3 1) = r := by
  obtain ⟨f, -, -, h1, -, hF⟩ := cohnElkiesFunctionDimEight_holds
  obtain ⟨him, hre⟩ := hF (EuclideanSpace.single 3 1)
  exact ⟨f, h1, _, hre, Complex.ext (by simp) (by simpa using him)⟩

/-- A corollary: a Cohn-Elkies function in dimension `8` also exists for every radius `r ≥ √2`. -/
example (r : ℝ) (hr : Real.sqrt 2 ≤ r) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℝ, IsCohnElkiesFunction r f := by
  obtain ⟨f, hrad, h0, h1, hneg, hF⟩ := cohnElkiesFunctionDimEight_holds
  exact ⟨f, hrad, h0, h1, fun x hx => hneg x (hr.trans hx), hF⟩

end MathlibExtTest.Analysis.CohnElkiesMagicFunctionsOWR782Problem004CohnElkiesFunctionDimEightHolds
