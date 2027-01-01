/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SelfCyclingFermentorDefs

/-!
# Tests for the self-cycling fermentor model

For `r = 1/2`, `s_in = 3` and `s̄ = 1`: the post-decanting level `s̄⁺ = 2`; the cycle growth
`μ = s̄⁺ - s̄ = 1` with no decay; and a non-vacuity witness for `IsSolution`, the state with no
biomass and the nutrient held at `s̄⁺`, whose nutrient path has no decanting time.
-/

open Filter Set
open scoped Topology
open Domains.Biology.Dynamics.SelfCyclingFermentor

namespace DomainsTest.Biology.Dynamics.SelfCyclingFermentorDefs

example : postDecant (1 / 2) 3 1 = 2 := by
  norm_num [postDecant]

/-- With no decay, the cycle growth is the length `s̄⁺ - s̄` of the cycle's nutrient range. -/
example : cycleGrowth (n := 1) (fun _ s => s) (fun _ => 0) (1 / 2) 3 1 0 = 1 := by
  simp only [cycleGrowth, zero_div, sub_zero]
  rw [intervalIntegral.integral_const]
  norm_num [postDecant]

/-- With no biomass, the nutrient stays at `s̄⁺ = 2`: a solution without decanting events. -/
example : IsSolution (n := 1) (fun _ s => s) (fun _ => 0) (1 / 2) 3 1 (fun _ => 2)
    (fun _ _ => 0) := by
  refine ⟨fun _ _ => by norm_num, fun t _ => ⟨?_, fun _ => ?_⟩, fun t _ => Or.inl ⟨?_, fun _ => ?_⟩⟩
  · simpa using hasDerivWithinAt_const t (Ici t) (2 : ℝ)
  · simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  · simpa using hasDerivWithinAt_const t (Iic t) (2 : ℝ)
  · simpa using hasDerivWithinAt_const t (Iic t) (0 : ℝ)

/-- A constant nutrient path above the trigger level has no decanting time. -/
example : decantTimes (fun _ => (2 : ℝ)) 1 = ∅ := by
  ext t
  simp only [decantTimes, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ h
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ)) (f := 𝓝[<] t)) h
  norm_num at this

end DomainsTest.Biology.Dynamics.SelfCyclingFermentorDefs
