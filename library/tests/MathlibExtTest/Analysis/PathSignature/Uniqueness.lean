/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PathSignature.Uniqueness

open MeasureTheory MathlibExt.Analysis.PathSignature
open MathlibExt.Analysis.PathSignature.TreeLikeWanted

namespace MathlibExtTest.Analysis.PathSignature.Uniqueness

-- Reflection about the midpoint reverses this velocity, so the second half of the
-- path cancels the first. Recover a height function without specifying it.
example (v : Fin 2 → ℝ → ℝ) (hv : ∀ i a b, IntervalIntegrable (v i) volume a b)
    (hsym : ∀ i t, v i t = -v i (1 - t)) :
    IsTreeLike (fun t => WithLp.toLp 2 (fun i => ∫ u in (0 : ℝ)..t, v i u) :
      ℝ → EuclideanSpace ℝ (Fin 2)) 1 := by
  apply (isTreeLike_iff_signature_eq_tensorOne zero_le_one v (fun i => hv i 0 1)).mpr
  have hrev : signature v (1 / 2) 1 = signature v (1 / 2) 0 := by
    funext w
    have h := signature_reverse_eq v (1 / 2) (1 / 2) 1 w
    norm_num at h
    rwa [← show v = (fun i t => -v i (1 - t)) from funext fun i => funext (hsym i)] at h
  rw [signature_eq_tensorMul hv 0 (1 / 2) 1, hrev, ← signature_eq_tensorMul hv]
  exact funext (signature_self v 0)

-- On a degenerate interval the velocity need not be measurable anywhere else.
example (v : Fin 2 → ℝ → ℝ) : signature v 0 0 = tensorOne := by
  apply (isTreeLike_iff_signature_eq_tensorOne le_rfl v (fun _ => by simp)).mp
  refine ⟨fun _ => 0, continuousOn_const, fun _ _ => le_rfl, rfl, rfl, ?_⟩
  intro s hs t ht
  obtain rfl : s = 0 := le_antisymm hs.2 hs.1
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1
  simp

end MathlibExtTest.Analysis.PathSignature.Uniqueness
