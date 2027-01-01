/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SymmetricEnergy

open Set MeasureTheory MathlibExt.Analysis.SymmetricEnergy
open scoped RealInnerProductSpace

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X Y : ℝ → E} (hc : ContinuousOn X (Icc 0 1))
    (hy : MemLp Y 2 (volume.restrict (Ioo 0 1))) (hu : MemLp X 2 (volume.restrict (Ioo 0 1)))
    (hx : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, X t - X s = ∫ r in s..t, Y r) :
    ∃ a : ℝ → ℝ, AbsolutelyContinuousOnInterval a 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 1), a t = ‖X t‖ ^ 2 ∧ HasDerivAt a (2 * ⟪X t, Y t⟫) t := by
  simpa only [real_inner_self_eq_norm_sq] using energy_identity zero_lt_one hc hy hu hx
    (s := univ) (ae_of_all _ fun _ => mem_univ _) (fun _ _ _ _ => real_inner_comm _ _)
