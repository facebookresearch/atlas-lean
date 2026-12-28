/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRandomTransmissionRate
import Mathlib.Tactic.NormNum

/-!
# Tests for the SI epidemic with a random transmission rate
-/

namespace DomainsTest.Biology.Epidemiology.SIRandomTransmissionRate

open Set Filter Topology Real
open Domains.Biology.Epidemiology.SIRandomTransmissionRate

-- With the constant rate `1` and `s₀ = 1/2`, the page's formula is a solution.
example : IsSIPath (fun _ => 1) (1 / 2)
    (fun t => 1 / (1 + (1 / (1 / 2) - 1) * exp (∫ _ in (0 : ℝ)..t, (1 : ℝ)))) :=
  (pathwise_solution continuousOn_const ⟨by norm_num, by norm_num⟩).1

-- With the constant rate `1` the integrated intensity is `t`, which has no finite limit, so the
-- susceptible fraction tends to `0`.
example : Tendsto (fun t => 1 / (1 + (1 / (1 / 2 : ℝ) - 1) * exp (∫ _ in (0 : ℝ)..t, (1 : ℝ))))
    atTop (𝓝 0) := by
  rcases (pathwise_solution (β := fun _ => (1 : ℝ)) continuousOn_const (s₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩).2.2 (fun _ _ => one_pos) with ⟨h, -, hH, -⟩ | ⟨-, hF⟩
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hH
    exact absurd hH (not_tendsto_nhds_of_tendsto_atTop tendsto_id h)
  · exact hF

end DomainsTest.Biology.Epidemiology.SIRandomTransmissionRate
