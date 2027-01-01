/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BackwardUniqueness

open Set MeasureTheory MathlibExt.Analysis.SymmetricEnergy
open scoped RealInnerProductSpace

example {X Y : ℝ → ℝ} (hc : ContinuousOn X (Icc 0 1))
    (hy : MemLp Y 2 (volume.restrict (Ioo 0 1))) (hu : MemLp X 2 (volume.restrict (Ioo 0 1)))
    (hx : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, X t - X s = ∫ r in s..t, Y r)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 1), Y t = -X t) (hz : X 1 = 0) : X 0 = 0 := by
  refine backward_uniqueness zero_lt_one hc hy hu hx (s := univ)
    (ae_of_all _ fun _ => mem_univ _) (fun _ _ _ _ => real_inner_comm _ _)
    (b := fun _ => 0) integrableOn_zero (fun _ => le_rfl) ?_ hz 0 (left_mem_Icc.mpr zero_le_one)
  filter_upwards [hd] with t ht
  simp [ht]
