/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.OrthogonalBasisProjection

namespace MathlibExtTest.Analysis.InnerProductSpace.OrthogonalBasisProjection

open Module

-- On a complex line with a basis vector of length two, the coefficient is divided by four.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : Submodule ℂ E}
    [U.HasOrthogonalProjection] (b : Basis Unit ℂ U) (h : ‖b ()‖ = 2) (x : E) :
    U.orthogonalProjectionOnto x = (inner ℂ (b () : E) x / 4) • b () := by
  have hp := b.orthogonalProjectionOnto_eq_sum_of_pairwise_orthogonal Subsingleton.pairwise x
  norm_num [h] at hp
  exact hp

-- Normalizing the basis recovers the formula with no denominators.
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {U : Submodule ℝ E} [U.HasOrthogonalProjection] (b : Basis ι ℝ U) (hb : Orthonormal ℝ b)
    (x : E) : U.orthogonalProjectionOnto x = ∑ i, inner ℝ (b i : E) x • b i := by
  simpa [hb.norm_eq_one] using b.orthogonalProjectionOnto_eq_sum_of_pairwise_orthogonal hb.2 x

end MathlibExtTest.Analysis.InnerProductSpace.OrthogonalBasisProjection
