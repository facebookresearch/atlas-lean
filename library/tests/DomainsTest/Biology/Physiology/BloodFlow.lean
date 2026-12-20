/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.BloodFlow
import Mathlib.Tactic.NormNum

/-!
# Tests for the one-dimensional blood-flow model with viscous damping

For `ρ = α = μ = Aᵣ = G₀ = 1` and `β = 2`:

* the pressure exponent is `γ = 2 > 1`;
* the zero area is vacuum;
* the state at rest, area `1` and flow rate and velocity `0` everywhere, is a classical solution.
-/

open WantedExt.Biology.BloodFlowWanted
open scoped NNReal

namespace DomainsTest.Biology.Physiology.BloodFlow

/-- The model with `ρ = α = μ = Aᵣ = G₀ = 1` and `β = 2`. -/
noncomputable abbrev testModel :=
  one_dimensional_blood_flow_model_with_viscous_damping 1 1 1 1 1 2
    one_pos le_rfl one_pos one_pos one_pos two_pos

/-- The pressure exponent is `γ = 2`, and it exceeds `1`. -/
example : testModel.1.pressureExponent = 2 ∧ 1 < testModel.1.pressureExponent := by
  refine ⟨?_, one_lt_pressureExponent _ _ _ _ _ _ _ _ _ _ _ _⟩
  rw [testModel.2.2.1]
  norm_num

/-- The zero area is vacuum. -/
example : testModel.1.isVacuum 0 :=
  (testModel.2.2.2.2.2.2.2.1 0).2 rfl

/-- The state at rest is a classical solution. -/
example : testModel.1.isSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) := by
  have hflux := testModel.2.2.2.2.2.1
  have hdamp := testModel.2.2.2.2.2.2.1
  refine (testModel.2.2.2.2.2.2.2.2 _ _ _).2 ⟨fun _ _ => by simp, fun x t _ => ?_⟩
  refine ⟨0, 0, 0, 0, 0, 0, fun _ => 0, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, Filter.Eventually.of_forall fun y => ?_, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, by norm_num, by norm_num⟩
  · rw [hflux]
    simp
  · rw [hdamp]
    simp

end DomainsTest.Biology.Physiology.BloodFlow
