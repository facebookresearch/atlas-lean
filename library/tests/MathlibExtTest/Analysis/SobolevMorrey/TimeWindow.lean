/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.TimeWindow

/-! # The sample may approach the terminal time from the interior. -/

open MeasureTheory Set MathlibExt.Analysis.BoxKernel

example {f : ℝ → ℝ} (hf : IntegrableOn (fun s => f s ^ 2) (Ioo 0 1) volume) :
    ∃ s ∈ Ioo (0 : ℝ) 1, 1 / 2 ≤ s ∧ f s ^ 2 ≤ 2 * ∫ y in Ioo 0 1, f y ^ 2 := by
  obtain ⟨s, hs, _, hd, hb⟩ := nearby_time (t := 1) (δ := 1 / 2) (by norm_num)
    (by norm_num) hf (P := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨s, hs, by linarith [(abs_le.mp hd).2], by linarith⟩
