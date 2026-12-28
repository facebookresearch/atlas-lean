/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesTwoMachineOpenShopTwoDelayValuesMemNP

/-!
# Tests for the two-machine open-shop NP certificate theorem
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance WellFormed)
open BitstringEncoding ComplexityTheory

private def feasible : TwoMachineFlowShopTwoDelayValuesInstance :=
  (1, 2, [(2, 1, 1), (1, 1, 2)], 4)

private theorem feasible_accepts :
    twoMachineOpenShopTwoDelayValuesDec (bitEncode feasible) = true := by
  simp only [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · simp [WellFormed, feasible]
  · refine ⟨fun j => if j = 0 then 0 else 3, fun j => if j = 0 then 3 else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      change j < 2 at hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · intro j hj k hk hne
      change j < 2 at hj
      change k < 2 at hk
      have : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro j hj k hk hne
      change j < 2 at hj
      change k < 2 at hk
      have : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro j hj
      change j < 2 at hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide

private def tooShort : TwoMachineFlowShopTwoDelayValuesInstance := (1, 2, [(2, 1, 1)], 3)

private theorem tooShort_rejects :
    twoMachineOpenShopTwoDelayValuesDec (bitEncode tooShort) = false := by
  simp only [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, a, b, hK, _, _, hdelay⟩
  have h := hK 0 (by decide)
  have hd := hdelay 0 (by decide)
  change a 0 + 2 ≤ 3 ∧ b 0 + 1 ≤ 3 at h
  change a 0 + 2 + 1 ≤ b 0 ∨ b 0 + 1 + 1 ≤ a 0 at hd
  omega

private def invalidDelay : TwoMachineFlowShopTwoDelayValuesInstance := (1, 2, [(2, 1, 3)], 10)

private theorem invalidDelay_rejects :
    twoMachineOpenShopTwoDelayValuesDec (bitEncode invalidDelay) = false := by
  simp [twoMachineOpenShopTwoDelayValuesDec, WellFormed, invalidDelay]

/-- The same verifier has bounded accepting evidence for a schedule that uses both operation
orders and rejects every bounded certificate for the three kinds of negative input below. -/
example : ∃ (p : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool),
    IsPolyTime verify ∧
      (∃ w, w.length ≤ p.eval (bitEncode feasible).length ∧ verify (bitEncode feasible, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode tooShort).length → ¬ verify (bitEncode tooShort, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode invalidDelay).length →
        ¬ verify (bitEncode invalidDelay, w)) ∧
      (∀ w, w.length ≤ p.eval 0 → ¬ verify ([], w)) := by
  obtain ⟨p, verify, hpoly, spec⟩ := twoMachineOpenShopTwoDelayValues_mem_NP
  refine ⟨p, verify, hpoly, (spec _).mp feasible_accepts, ?_, ?_, ?_⟩
  · intro w hw hv
    simpa [tooShort_rejects] using (spec _).mpr ⟨w, hw, hv⟩
  · intro w hw hv
    simpa [invalidDelay_rejects] using (spec _).mpr ⟨w, hw, hv⟩
  · intro w hw hv
    have h := (spec []).mpr ⟨w, hw, hv⟩
    have hdecode : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) [] = none := rfl
    simpa [twoMachineOpenShopTwoDelayValuesDec, hdecode] using h

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
