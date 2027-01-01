/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.RiceRuinaCriticalStiffness
import Mathlib.Tactic.NormNum

/-!
# Checks for the Rice–Ruina stiffness threshold

With unit normal stress, driving speed, characteristic distance and direct effect, the choice
`b = 2` gives critical stiffness 1 without inertia and 2 for unit mass.
-/

open WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted

-- Equality of the friction parameters belongs to the stable regime.
example (k : ℝ) (hk : 0 < k) :
    LinStable (LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField false k 1 1 1 1 1) ![1, 1]).toLinearMap) := by
  simpa using (rice_ruina_rate_and_state_critical_stiffness false 1 0 1 1 1 1
    one_pos one_pos one_pos one_pos one_pos).2.2.1 le_rfl |>.2 k hk

-- The same spring lies on opposite sides of the two thresholds.
example :
    LinUnstable (LinearMap.toMatrix'
      (fderiv ℝ (blockField true 1 (3 / 2) 1 0 1 2 1 1) ![0, 1, 1]).toLinearMap) ∧
    LinStable (LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField true (3 / 2) 1 1 2 1 1) ![1, 1]).toLinearMap) := by
  have h := (rice_ruina_rate_and_state_critical_stiffness true 1 0 1 2 1 1
    one_pos one_pos (by norm_num) one_pos one_pos).2.2.2 (by norm_num)
  constructor
  · simpa using (h.1 1 one_pos).2.1 (3 / 2) (by norm_num) (by norm_num)
  · simpa using h.2.1 (3 / 2) (by norm_num)

-- At the inertial threshold the angular frequency is one for either law.
example (slip : Bool) :
    let J := LinearMap.toMatrix'
      (fderiv ℝ (blockField slip 1 2 1 0 1 2 1 1) ![0, 1, 1]).toLinearMap
    IsEigenvalue J Complex.I ∧ IsEigenvalue J (-Complex.I) := by
  have h := ((rice_ruina_rate_and_state_critical_stiffness slip 1 0 1 2 1 1
    one_pos one_pos (by norm_num) one_pos one_pos).2.2.2 (by norm_num)).1 1 one_pos
  norm_num at h ⊢
  exact ⟨h.2.2.1, h.2.2.2.1⟩
