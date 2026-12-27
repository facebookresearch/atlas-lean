/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.StatisticalMechanics.ChordCurrentLegendre
import Mathlib.Data.EReal.Operations

/-! # Finite and infinite values of the chord-current transform -/

open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

namespace DomainsTest.StatisticalMechanics.ChordCurrentLegendre

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [Nonempty Ω]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (ω₀ : Ω) (α : ι → ℝ)

example (x : ℝ) (hx : M.H ω₀ α = (x : EReal)) :
    M.H ω₀ (-α) = ((x + ∑ l, M.affinity hM.isTree l * α l : ℝ) : EReal) := by
  rw [M.H_neg hM, hx, EReal.coe_add]

include hM in
example (h : M.H ω₀ α = ⊤) : M.H ω₀ (-α) = ⊤ := by
  rw [M.H_neg hM, h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

end DomainsTest.StatisticalMechanics.ChordCurrentLegendre
