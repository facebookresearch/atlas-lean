/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.SignAveragingOuterProduct

namespace MathlibExtTest.Analysis.InnerProductSpace.SignAveragingOuterProduct

open MathlibExt.Analysis.InnerProductSpace.SignAveragingOuterProduct MeasureTheory
open scoped Matrix

-- The lemma on the circle `S¹ ⊂ ℝ²` for the off-diagonal entry `(0, 1)`.
example :
    ∫ x, ((((2 : ℝ) ^ 2)⁻¹ • ∑ D ∈ Finset.univ.image
        (fun ε : Fin 2 → ℤˣ => Matrix.diagonal fun k => ((ε k : ℤ) : ℝ)),
          Matrix.vecMulVec (D *ᵥ ⇑x) (D *ᵥ ⇑x)) 0 1)
        ∂((μH[((2 : ℕ) : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ •
          (μH[((2 : ℕ) : ℝ) - 1]).restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      ∫ x, Matrix.vecMulVec ⇑x ⇑x 0 1
        ∂((μH[((2 : ℕ) : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ •
          (μH[((2 : ℕ) : ℝ) - 1]).restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  sign_averaging_outer_product_mean 2 le_rfl 0 1

-- The integrand parses as intended: the factor `2⁻ᵈ` multiplies the whole sum, and the entry is
-- taken after averaging.
example (d : ℕ) (x : Fin d → ℝ) (i j : Fin d)
    (𝒟 : Finset (Matrix (Fin d) (Fin d) ℝ)) :
    (((2 : ℝ) ^ d)⁻¹ • ∑ D ∈ 𝒟, Matrix.vecMulVec (D *ᵥ x) (D *ᵥ x)) i j =
      ((2 : ℝ) ^ d)⁻¹ * ∑ D ∈ 𝒟, (D *ᵥ x) i * (D *ᵥ x) j := by
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

end MathlibExtTest.Analysis.InnerProductSpace.SignAveragingOuterProduct
