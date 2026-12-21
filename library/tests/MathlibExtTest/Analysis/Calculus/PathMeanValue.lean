/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PathMeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

-- A singleton interval still uses the ordinary derivative at its endpoint.
example {g : ℝ → Y} {a u v : ℝ} (hg : ContDiffOn ℝ 1 g (Ioo u v)) (ha : a ∈ Ioo u v) :
    ‖g a - g a‖ ≤ (a - a) * ‖deriv g a‖ := by
  have hsub : Icc a a ⊆ Ioo u v := by simpa only [Icc_self, singleton_subset_iff] using ha
  simpa only [Icc_self, image_singleton, csSup_singleton] using
    hg.norm_sub_le_mul_sSup_norm_deriv le_rfl hsub

-- For a straight path the supremum reduces to the norm of its constant velocity.
example (y : Y) {a b u v : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo u v) :
    ‖b • y - a • y‖ ≤ (b - a) * ‖y‖ := by
  have hg : ContDiffOn ℝ 1 (fun t : ℝ => t • y) (Ioo u v) :=
    (contDiff_id.smul contDiff_const).contDiffOn
  have hd (t : ℝ) : deriv (fun s : ℝ => s • y) t = y := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).deriv
  simpa only [hd, (nonempty_Icc.mpr hab).image_const, csSup_singleton] using
    hg.norm_sub_le_mul_sSup_norm_deriv hab hsub
