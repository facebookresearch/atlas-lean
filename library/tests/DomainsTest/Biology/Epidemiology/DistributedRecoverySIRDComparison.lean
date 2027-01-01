/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DistributedRecoverySIRDComparison
import Mathlib.Tactic.Linarith

/-!
# Tests of the distributed SIRD comparison

The fully infected population allows arbitrary nonnegative transmission. The exponential
incidence example separates the two rates by more than 17.
-/

open Domains.Biology.Epidemiology.DistributedRecoverySIRD

namespace DomainsTest.Biology.Epidemiology.DistributedRecoverySIRD

-- At S = 0 the quotient cannot identify β, but positivity still holds without continuity of β.
example (β : ℝ → ℝ) (hβ : ∀ t, 0 < t → 0 ≤ β t) (t : ℝ) (ht : 0 < t) :
    ∃ S I R D, IsSolution 1 1 β (fun _ => 0) (fun _ => 0) S I R D ∧ S t = 0 ∧ 0 < I t := by
  have h : IsSolution 1 1 β (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) := by
    constructor <;> intros <;> simp [continuousWithinAt_const, hasDerivAt_const]
  exact ⟨_, _, _, _, h, rfl, ((positivity_stepKernel_inversion.1 h le_rfl hβ).1 t ht).2.1⟩

-- With the prescribed incidence, the approximation strictly overestimates the derivative.
example :
    let J := fun t : ℝ => Real.exp (0.3 * t)
    let P := fun t => ∫ η in max 0 (t - 5)..t, (1 - (t - η) / 5) * J η
    deriv P 15 + 17 < J 15 - P 15 / 5 := by
  intro J P
  obtain ⟨-, hd, ha, hb⟩ := positivity_stepKernel_inversion.2
  rw [hd.deriv]
  unfold P J
  have h₁ := (abs_lt.mp ha).2
  have h₂ := (abs_lt.mp hb).1
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁, h₂]

end DomainsTest.Biology.Epidemiology.DistributedRecoverySIRD
