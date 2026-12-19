/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA265233Asymptotics

/-! # Test the asymptotic for A265233 in normalized form -/

open Filter MathlibExt.NumberTheory.OeisA265233Wanted
open scoped Topology

example : Tendsto (fun n : ℕ => n * (a265233 n : ℝ) / 12 ^ n) atTop
    (𝓝 (Real.sqrt 3 / (6 * Real.pi))) := by
  have hne : ∀ᶠ n : ℕ in atTop, Real.sqrt 3 / (6 * Real.pi) * 12 ^ n / n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp a265233_isEquivalent
  have h' := h.const_mul (Real.sqrt 3 / (6 * Real.pi))
  rw [mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp
