/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers

namespace MetaMathlibExt

open Set
open scoped Pointwise

-- With no layers in the first block, only the separately adjoined zero remains, even for {1}.
example :
    ({0} ∪ ⋃ n : ℕ, ⋃ u ∈ Finset.range 0, ((2 : ℝ) ^ n)⁻¹ • selfSimilarLayer {1} u) = {0} := by
  simp

-- The singleton {1} is its own zeroth layer. The scaled terms are exactly the reciprocal
-- powers of two (including 1 at n = 0), rather than the powers of two themselves.
example :
    ({0} ∪ ⋃ n : ℕ, ⋃ u ∈ Finset.range 1, ((2 : ℝ) ^ n)⁻¹ • selfSimilarLayer {1} u) =
      {0} ∪ range (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) := by
  have hD : derivedSet ({1} : Set ℝ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx1 : x = 1 := mem_singleton_iff.mp
      ((isClosed_iff_derivedSet_subset _).mp isClosed_singleton hx)
    subst x
    simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
      sdiff_self, closure_empty, notMem_empty] at hx
  have hlayer : selfSimilarLayer ({1} : Set ℝ) 0 = {1} := by
    rw [selfSimilarLayer_zero, hD, sdiff_empty]
  simp only [Finset.mem_range, Nat.lt_one_iff, iUnion_iUnion_eq_left, hlayer,
    smul_set_singleton, smul_eq_mul, mul_one, iUnion_singleton_eq_range]

-- A client can identify any module-zero self-similar compact set, not just an input singleton.
example {K : Set ℝ} (hK : IsSelfSimilarCompactSet K 0 2) : K = {0} := by
  simpa using isSelfSimilarCompactSet_eq_union_layers hK

end MetaMathlibExt
