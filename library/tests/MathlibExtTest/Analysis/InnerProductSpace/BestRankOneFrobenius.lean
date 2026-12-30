/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BestRankOneFrobenius

/-! # Rank-one approximation when the leading singular value is repeated -/

open scoped Matrix.Norms.Frobenius

-- Both coordinate directions attain the norm of the identity, so either projection is optimal.
example (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.rank ≤ 1) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.vecMulVec (⇑v) (star (⇑v))‖ ≤ ‖1 - B‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hid : A.toEuclideanLin = LinearMap.id := by
    ext x i
    simp [A]
  have hc : A.toEuclideanLin.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ := by
    ext x
    simp [hid]
  have h := Matrix.bestRankOne_frobenius_of_norm_eq_opNorm A v hv (by
    rw [hc, hid, LinearMap.id_apply, hv, ContinuousLinearMap.norm_id])
  simpa only [hid, LinearMap.id_apply] using h.2 B hB
