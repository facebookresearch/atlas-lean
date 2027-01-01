/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AntigenicityBounds
public import DomainsTest.Biology.Epidemiology.Antigenicity
import Mathlib.Tactic.NormNum

/-! Tests of the two regimes for the weighted total. -/

open Set Domains.Biology.Epidemiology.Antigenicity

namespace DomainsTest.Biology.Epidemiology.Antigenicity

/-- Unit time and rate parameters, with infectious fraction one half. -/
@[expose] public noncomputable def model (a : ℝ) (ha : 0 ≤ a) : Parameters :=
  ⟨1, 1, 1, 1, 1, a, 1 / 2, one_pos, one_pos, one_pos, one_pos, one_pos, ha, by norm_num⟩

variable {x : ℝ → Fin 4 → ℝ} {b t : ℝ}

/-- The equality case `η = 0` uses the linear bound. -/
example (sol : Solves (model 1 zero_le_one) response x b) (hi : Admissible (x 0))
    (ht : t ∈ Icc 0 b) :
    total (model 1 zero_le_one) (x t) ≤ total (model 1 zero_le_one) (x 0) + t := by
  simpa [model] using (sol.admissible_and_total_le response_saturating hi ht).2.1
    (by norm_num [model, Parameters.eta])

/-- At `a = 2`, the positive net coefficient equals one. -/
example (sol : Solves (model 2 zero_le_two) response x b) (hi : Admissible (x 0))
    (ht : t ∈ Icc 0 b) : total (model 2 zero_le_two) (x t) ≤
      total (model 2 zero_le_two) (x 0) * Real.exp t + (Real.exp t - 1) := by
  have hγ : (model 2 zero_le_two).gamma = 1 := by
    norm_num [Parameters.gamma, Parameters.eta, model]
  have h := (sol.admissible_and_total_le response_saturating hi ht).2.2
    (by norm_num [model, Parameters.eta])
  rwa [hγ, show (model 2 zero_le_two).β = 1 from rfl, one_mul, div_one, one_mul] at h

end DomainsTest.Biology.Epidemiology.Antigenicity
