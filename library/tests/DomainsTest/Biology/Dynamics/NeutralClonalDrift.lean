/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.NeutralClonalDrift
import Mathlib.Tactic

/-! # Neutral fixation at unequal starting distances from the endpoints -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open WantedExt.Biology.NeutralClonalDriftWanted

namespace DomainsTest.Biology.Dynamics.NeutralClonalDrift

-- With five cells, not every absorption is a fixation. In this example the conditional mean
-- is larger than the unconditioned mean and smaller than the single-cell conditional mean.
example : let P := cloneLaw 5 2 (by norm_num)
    P (fixationEvent 5 2 2) = ENNReal.ofReal (2 / 5) ∧
    (∫⁻ ω, absorptionTime 5 2 2 ω ∂P) = ENNReal.ofReal (3 / 2) ∧
    (∫⁻ ω, absorptionTime 5 2 2 ω ∂ProbabilityTheory.cond P (fixationEvent 5 2 2)) =
      ENNReal.ofReal (7 / 4) ∧
    (∫⁻ ω, absorptionTime 5 2 1 ω ∂ProbabilityTheory.cond P (fixationEvent 5 2 1)) = 2 := by
  obtain ⟨p, _, m, w, one⟩ := neutral_clonal_drift 5 (by decide) 2 (by norm_num) 2
    (by decide) (by decide)
  norm_num at p m w one ⊢
  exact ⟨p, m, w, one⟩

private def noise (toState : Fin 3) : CloneNoise 2 := fun _ => (fun _ => toState, 6)

-- Deterministic first-step check, independent of the expectation formula. The same first
-- clock gives the same absorption time for either jump, but the event distinguishes its mark.
private lemma singleJump (j : Fin 3) (hj : j = 0 ∨ j = 2) :
    absorptionTime 2 2 1 (noise j) = ENNReal.ofReal (3 / 2) ∧
    (noise j ∈ fixationEvent 2 2 1 ↔ j = 2) := by
  let Q := cloneSizeRateMatrix 2 2
  let A : Set (Fin 3) := {k | k.val = 0 ∨ k.val = 2}
  have hjA : j ∈ A := by rcases hj with rfl | rfl <;> decide
  have hz : Q j j = 0 := by rcases hj with rfl | rfl <;> norm_num [Q, cloneSizeRateMatrix]
  have stop : ctmcHoldingTime Q j (ctmcShift 1 (noise j)) 0 = ∞ := by
    simp [ctmcHoldingTime, ctmcJumpChain, hz]
  have start : ctmcHoldingTime Q 1 (noise j) 0 = ENNReal.ofReal (3 / 2) := by
    norm_num [Q, cloneSizeRateMatrix, ctmcHoldingTime, ctmcJumpChain, noise]
  have entry := ctmcHittingTime_eq_zero hjA (stop ▸ ENNReal.zero_lt_top)
  have eq := ctmcHittingTime_eq_add (Q := Q) (i := 1) (A := A) (by decide) (noise j)
  change ctmcHittingTime Q 1 A (noise j) = _ + ctmcHittingTime Q j A _ at eq
  rw [entry, add_zero, start] at eq
  refine ⟨eq, ?_⟩
  change (ctmcHittingTime Q 1 A (noise j) < ∞ ∧
    (ctmcPath Q 1 (noise j) (ctmcHittingTime Q 1 A (noise j)).toNNReal).val = 2) ↔ j = 2
  rw [eq, ctmcPath_eq_ite, start, ite_eq_right (by simp), tsub_self]
  change (ENNReal.ofReal (3 / 2) < ∞ ∧ (ctmcPath Q j (ctmcShift 1 (noise j)) 0).val = 2) ↔ _
  rw [ctmcPath_eq_ite, stop, ite_eq_left (by simp)]
  rcases hj with rfl | rfl <;> norm_num

example : absorptionTime 2 2 1 (noise 0) = absorptionTime 2 2 1 (noise 2) ∧
    noise 0 ∉ fixationEvent 2 2 1 ∧ noise 2 ∈ fixationEvent 2 2 1 := by
  obtain ⟨t₀, f₀⟩ := singleJump 0 (Or.inl rfl)
  obtain ⟨t₂, f₂⟩ := singleJump 2 (Or.inr rfl)
  exact ⟨t₀.trans t₂.symm, mt f₀.mp (by decide), f₂.mpr rfl⟩

-- At the upper endpoint absorption is immediate, but the first holding time is infinite.
example (ω : CloneNoise 5) : absorptionTime 5 2 5 ω = 0 ∧
    ctmcHoldingTime (cloneSizeRateMatrix 5 2) 5 ω 0 = ∞ := by
  have hold : ctmcHoldingTime (cloneSizeRateMatrix 5 2) 5 ω 0 = ∞ := by
    simp [ctmcHoldingTime, ctmcJumpChain, cloneSizeRateMatrix]
  refine ⟨ctmcHittingTime_eq_zero ?_ (hold ▸ ENNReal.zero_lt_top), hold⟩
  exact Or.inr rfl

end DomainsTest.Biology.Dynamics.NeutralClonalDrift
