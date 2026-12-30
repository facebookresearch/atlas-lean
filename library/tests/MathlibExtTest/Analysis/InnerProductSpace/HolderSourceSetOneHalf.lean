/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.HolderSourceSetOneHalf

/-!
# Tests for Hölder source sets of order one half

For the projection onto a closed subspace, the two range formulas recover the subspace
and its intersection with the ball. The radius tests apply to arbitrary operators.
-/

namespace MathlibExtTest.Analysis.InnerProductSpace.HolderSourceSetOneHalf

open ContinuousLinearMap
open scoped InnerProduct

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

example (U : Submodule ℂ H₁) [CompleteSpace U] :
    ((U.orthogonalProjectionOnto† ∘L U.orthogonalProjectionOnto) ^ (1 / 2 : ℝ)).range = U := by
  rw [range_adjoint_comp_self_rpow_one_half_eq_range_adjoint, U.adjoint_orthogonalProjectionOnto]
  exact U.range_subtype

example (U : Submodule ℂ H₁) [CompleteSpace U] (E : ℝ) :
    U.orthogonalProjectionOnto.holderSourceSet (1 / 2) E =
      Metric.closedBall 0 E ∩ (U : Set H₁) := by
  rw [holderSourceSet_one_half, U.adjoint_orthogonalProjectionOnto]
  exact Subtype.image_closedBall (0 : U) E

example (T : H₁ →L[ℂ] H₂) {E : ℝ} (hE : E < 0) : T.holderSourceSet (1 / 2) E = ∅ := by
  rw [holderSourceSet_one_half, Metric.closedBall_eq_empty.mpr hE, Set.image_empty]

example (T : H₁ →L[ℂ] H₂) : T.holderSourceSet (1 / 2) 0 = {0} := by
  rw [holderSourceSet_one_half, Metric.closedBall_zero, Set.image_singleton, map_zero]

end MathlibExtTest.Analysis.InnerProductSpace.HolderSourceSetOneHalf
