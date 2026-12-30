/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FutileCycleManySteadyStates

/-!
# Many positive steady states of the futile cycle checks

With two sites the lower bound `3` meets the upper bound `2n - 1`.
-/

open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted
open Domains.Biology.Biophysics.FutileCycleManySteadyStates

namespace DomainsTest.Biology.Biophysics.FutileCycleManySteadyStates

-- Some positive rate constants of the two-site cycle give exactly three positive steady states for
-- all small enough enzyme totals in the ratio `γ`.
example {Stot γ : ℝ} (hS : 0 < Stot) (hγ : 0 < γ) :
    ∃ κ : Rates 2, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ Etot Ftot : ℝ, 0 < Etot → 0 < Ftot → Ftot = Etot / γ →
      Etot / γ < ε₀ * Stot / γ → (positiveSteadyStates κ Etot Ftot Stot).encard = 3 := by
  obtain ⟨ε₀, hε, κ, ⟨h1, h2, h3, h4, h5, h6⟩, h⟩ :=
    exists_rates_le_encard_positiveSteadyStates (n := 2) (by norm_num) hS hγ
  refine ⟨κ, ε₀, hε, fun Etot Ftot hE hF hEF hlt => le_antisymm ?_ ?_⟩
  · exact encard_positiveSteadyStates_le (by norm_num) κ h1 h2 h3 h4 h5 h6 hE hF hS
  · exact (h Etot Ftot hE hF hEF hlt).1 even_two

end DomainsTest.Biology.Biophysics.FutileCycleManySteadyStates
