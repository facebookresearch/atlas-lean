/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.DotProductGradient

/-!
# Tests for gradients of real functions on `ι → ℝ`

* `dotL ![1, 2]` applied to `![3, 4]` is `11`.
* The linear form `w ↦ w ⬝ᵥ x` has gradient `x`, as a Fréchet derivative on `Fin 2 → ℝ` and in
  Mathlib's `HasGradientAt` API on `EuclideanSpace ℝ (Fin 2)`.
* Its directional derivative along `v` is `v ⬝ᵥ x`.
* Along the line `τ ↦ τ • ![1, 2]`, the dot product with `![3, 4]` has derivative `11`.
-/

namespace MathlibExtTest.DotProductGradient

open Real

example : dotL ![(1 : ℝ), 2] ![3, 4] = 11 := by
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

example (x z : Fin 2 → ℝ) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp w ⬝ᵥ x) (WithLp.toLp 2 x)
      (WithLp.toLp 2 z) :=
  hasGradientAt_ofLp (hasFDerivAt_dotProduct x z)

example (x z v : Fin 2 → ℝ) : HasDerivAt (fun t : ℝ => (z + t • v) ⬝ᵥ x) (v ⬝ᵥ x) 0 :=
  hasDerivAt_line_of_hasFDerivAt (hasFDerivAt_dotProduct x z) v

/-- Along the line `τ ↦ τ • ![1, 2]`, `τ ↦ ![3, 4] ⬝ᵥ (τ • ![1, 2])` has derivative `11`
within every set. -/
example (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ => ![(3 : ℝ), 4] ⬝ᵥ (τ • ![(1 : ℝ), 2])) 11 s t := by
  have h := hasDerivWithinAt_dotProduct ![(3 : ℝ), 4]
    (((hasDerivAt_id t).smul_const ![(1 : ℝ), 2]).hasDerivWithinAt (s := s))
  convert h using 1
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

end MathlibExtTest.DotProductGradient
