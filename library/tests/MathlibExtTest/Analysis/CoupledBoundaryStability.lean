/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CoupledBoundaryStability
import Mathlib.Tactic.NormNum

/-! # Zero residual determines the profile on a one-edge grid. -/

example {u v : ℕ → ℝ} (h₀ : v 0 = 0) (h₁ : u 1 = 1)
    (hc : u 1 - u 0 = (1 / 2) * (u 0 - v 0)) (hr : v 1 - v 0 = (1 / 2) * (u 1 - v 1)) :
    v 1 = 1 / 3 := by
  have h := FiniteDifference.coupled_boundary_stability (m := 1) (z := 1 / 2) (E := 0)
    (by norm_num) le_rfl (by norm_num) h₀ h₁
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [hc])
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [hr]) (k := 1) le_rfl
  have h' := abs_le.mp h.2
  norm_num at h'
  exact le_antisymm h'.2 h'.1
