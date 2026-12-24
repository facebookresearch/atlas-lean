/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.SeasonalSterileMosquito

/-!
# Switch and zero-density tests for the seasonal mosquito equation
-/

open Domains.Biology.PopulationDynamics.SeasonalSterileMosquito

namespace DomainsTest.Biology.PopulationDynamics.SeasonalSterileMosquito

variable (p : Params)

-- For a nonempty release phase the period endpoint belongs to the next release.
example (h : 0 < p.τ) : p.release p.T = p.g₀ := by
  simpa [h] using p.release_at_phase 1 (s := 0) ⟨le_rfl, p.T_pos⟩

-- At the switch into a nonempty release-free phase even the zero state is logistic.
example (h : p.τ < p.T) : p.rhs p.τ 0 = 0 ∧
    HasDerivAt (p.rhs p.τ) (p.a p.τ - p.μ p.τ) 0 := by
  have hg : p.release p.τ = 0 := by
    simpa using p.release_at_phase 0 (s := p.τ) ⟨p.τ_nonneg, h⟩
  exact ⟨by simp [p.rhs_of_release_eq_zero hg], by simpa [hg] using p.hasDerivAt_rhs_zero p.τ⟩

-- A zero-length release is absent even at the start of the period.
example (h : p.τ = 0) : p.release 0 = 0 := by
  simpa [h] using p.release_at_phase 0 (s := 0) ⟨le_rfl, p.T_pos⟩

-- With full-period releases there is no gap at the previous period boundary.
example (h : p.τ = p.T) : p.release (-p.T) = p.g₀ := by
  simpa [h, p.T_pos] using p.release_at_phase (-1) (s := 0) ⟨le_rfl, p.T_pos⟩

-- The sign at the bound is strict, even when the ratio attains its maximum.
example (t : ℝ) : p.rhs t p.capacity < 0 := p.rhs_neg (p.ratio_le_capacity t)

end DomainsTest.Biology.PopulationDynamics.SeasonalSterileMosquito
