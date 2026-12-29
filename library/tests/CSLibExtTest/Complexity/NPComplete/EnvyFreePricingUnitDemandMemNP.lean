/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandMemNP

/-!
# ENVY-FREE PRICING for unit-demand consumers NP membership tests

The tests decide two consumers who value one item `2` and `3`, with revenue bound `4` (met at
price `2`) and `5` (not met), and instances with no consumer and `2 ^ 64` items, where the revenue
bound `0` is met and the bound `1` is not. They extract the verifier that NP membership provides:
it accepts a bounded certificate for the first instance and rejects every bounded certificate for
the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.EnvyFreePricingUnitDemandMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

-- `accepts_encoding`, the two-consumer instances and their proofs follow the tests in
-- `CSLibExtTest.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs`.

private theorem accepts_encoding (i : EnvyFreePricingInstance) :
    envyFreePricingDec (bitEncode i) = true ↔ WellFormed i ∧ EnvyFreePricingFeasible i := by
  simp [envyFreePricingDec, bitDecode_bitEncode]

/-- One item valued `2` and `3` by two consumers: at price `2` both buy, for revenue `4`. -/
private abbrev twoBuyers : EnvyFreePricingInstance := (1, [[2], [3]], 4)

/-- The same consumers with revenue bound `5`. -/
private abbrev twoBuyersFive : EnvyFreePricingInstance := (1, [[2], [3]], 5)

private theorem twoBuyers_accepted : envyFreePricingDec (bitEncode twoBuyers) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed twoBuyers; decide, fun _ => 2,
    fun _ => some 0, ?_, by unfold twoBuyers; decide⟩
  intro c
  refine ⟨?_, fun j' => le_of_eq (congrArg _ (Subsingleton.elim j' 0))⟩
  revert c
  unfold twoBuyers
  decide

private theorem twoBuyersFive_rejected : envyFreePricingDec (bitEncode twoBuyersFive) = false := by
  cases h : envyFreePricingDec (bitEncode twoBuyersFive) with
  | false => rfl
  | true =>
    obtain ⟨-, p, a, hd, hrev⟩ := (accepts_encoding _).1 h
    change 5 ≤ ∑ c : Fin 2, (a c).elim 0 p at hrev
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)] at hrev
    have h₀ := hd 0
    have h₁ := hd 1
    have hp : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim j 0
    revert h₀ h₁ hrev
    cases a 0 <;> cases a 1 <;>
      simp only [twoBuyersFive, hp, InDemandSet, utility, Option.elim] <;> intros <;> simp_all <;>
        omega

/-- With no consumer and `2 ^ 64` items, the revenue bound `0` is met. -/
example : envyFreePricingDec (bitEncode ((2 ^ 64, [], 0) : EnvyFreePricingInstance)) = true :=
  (accepts_encoding _).2 ⟨by simp [WellFormed], fun _ => 0, fun c => c.elim0, fun c => c.elim0,
    by simp⟩

/-- With no consumer and `2 ^ 64` items, the revenue bound `1` is not met. -/
example : envyFreePricingDec (bitEncode ((2 ^ 64, [], 1) : EnvyFreePricingInstance)) = false := by
  cases h : envyFreePricingDec (bitEncode ((2 ^ 64, [], 1) : EnvyFreePricingInstance)) with
  | false => rfl
  | true =>
    obtain ⟨-, p, a, -, hrev⟩ := (accepts_encoding _).1 h
    simp at hrev

-- Adapted from the last example of
-- `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- The verifier that NP membership provides accepts a bounded certificate for the two consumers
with revenue bound `4` and rejects every bounded certificate when the bound is `5`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoBuyers).length ∧
      R (bitEncode twoBuyers, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode twoBuyersFive).length →
      R (bitEncode twoBuyersFive, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := envyFreePricing_mem_NP
  refine ⟨p, R, hR, (h _).mp twoBuyers_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode twoBuyersFive, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoBuyersFive_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.EnvyFreePricingUnitDemandMemNP
