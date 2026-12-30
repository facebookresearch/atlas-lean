/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Frequency

open Set MeasureTheory MathlibExt.Analysis.SymmetricEnergy

example {e : ℝ → ℝ} (he : AbsolutelyContinuousOnInterval e 0 1)
    (hp : ∀ r ∈ Icc 0 1, 0 ≤ e r) (hz : e 1 = 0)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo 0 1), 0 < e r → -(deriv e r / e r) ≤ 3) : e 0 = 0 := by
  refine frequency_zero he he hp (fun _ _ => le_rfl) hz (b := fun _ => 0) integrableOn_zero
    (fun _ => le_rfl) ?_ 0 (left_mem_Icc.mpr zero_le_one)
  filter_upwards [hd] with r hr
  intro h
  rw [sub_self, div_self h.ne']
  exact ⟨le_rfl, by norm_num; exact hr h⟩
