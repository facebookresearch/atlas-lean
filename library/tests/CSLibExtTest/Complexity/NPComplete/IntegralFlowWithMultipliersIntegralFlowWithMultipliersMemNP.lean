/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersIntegralFlowWithMultipliersMemNP

/-!
# Tests for INTEGRAL FLOW WITH MULTIPLIERS in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

open BitstringEncoding

private def cycle (middle target : ℕ) : IntegralFlowWithMultipliersInstance :=
  (3, 0, 2, [(0, 1, 2), (1, 2, 4), (2, 0, 1)], [0, middle, 0], target)

private theorem cycle_wellFormed : WellFormed (cycle 2 3) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, ?_, by decide⟩
  · intro a ha
    simp [cycle] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · intro v hv hs ht
    have h : v = 1 := by simp [cycle] at hv hs ht; omega
    subst v
    decide

private def cycleFlow : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 1
  | _ => 0

private theorem cycle_feasible : IntegralFlowWithMultipliersFeasible (cycle 2 3) := by
  refine ⟨cycleFlow, ?_, ?_, ?_⟩
  · intro k hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by simp [cycle] at hk; omega
    rcases h with rfl | rfl | rfl <;> decide
  · intro v hv hs ht
    have h : v = 1 := by simp [cycle] at hv hs ht; omega
    subst v
    decide
  · decide

private theorem cycle_infeasible : ¬ IntegralFlowWithMultipliersFeasible (cycle 2 5) := by
  rintro ⟨f, hc, _, hnet⟩
  have hcap : f 1 ≤ 4 := hc 1 (by decide)
  have hin : inflow (cycle 2 5) f 2 = f 1 := by
    simp [inflow, cycle, Finset.sum_filter, Finset.sum_range_succ]
  have hout : outflow (cycle 2 5) f 2 = f 2 := by
    simp [outflow, cycle, Finset.sum_filter, Finset.sum_range_succ]
  change (5 : ℤ) ≤ ↑(inflow (cycle 2 5) f 2) - ↑(outflow (cycle 2 5) f 2) at hnet
  rw [hin, hout] at hnet
  omega

private def sinkCycle : IntegralFlowWithMultipliersInstance :=
  (3, 0, 2, [(2, 1, 2), (1, 2, 4)], [0, 2, 0], 3)

private theorem sinkCycle_infeasible : ¬ IntegralFlowWithMultipliersFeasible sinkCycle := by
  rintro ⟨f, hc, hv, hn⟩
  have hcap : f 0 ≤ 2 := hc 0 (by decide)
  have hbalance : 2 * f 0 = f 1 := by
    simpa [sinkCycle, inflow, outflow, Finset.sum_filter, Finset.sum_range_succ] using
      hv 1 (by decide) (by decide) (by decide)
  have hnet : (3 : ℤ) ≤ (f 1 : ℤ) - f 0 := by
    simpa [sinkCycle, inflow, outflow, Finset.sum_filter, Finset.sum_range_succ] using hn
  omega

private theorem cycle_malformed : ¬ WellFormed (cycle 0 3) := by
  intro h
  have hm := h.2.2.2.2.2.2.1 1 (by decide) (by decide) (by decide)
  exact (by decide : ¬ 0 < (cycle 0 3).2.2.2.2.1.getD 1 0) hm

-- The same verifier accepts an amplified flow with an outgoing sink arc and rejects each of
-- an excessive demand, a sink cycle with insufficient net inflow, a zero internal multiplier,
-- and an incomplete encoding.
example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (cycle 2 3)).length ∧ R (bitEncode (cycle 2 3), w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (cycle 2 5)).length → ¬ R (bitEncode (cycle 2 5), w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode sinkCycle).length → ¬ R (bitEncode sinkCycle, w)) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (cycle 0 3)).length → ¬ R (bitEncode (cycle 0 3), w)) ∧
      (∀ w, w.length ≤ p.eval 0 → ¬ R ([], w)) := by
  obtain ⟨p, R, hR, h⟩ := integralFlowWithMultipliers_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_, ?_, ?_, ?_⟩
  · simpa [integralFlowWithMultipliersDec, bitDecode_bitEncode] using
      And.intro cycle_wellFormed cycle_feasible
  · intro w hw hr
    have hh := (h _).mpr ⟨w, hw, hr⟩
    simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, cycle_infeasible] at hh
  · intro w hw hr
    have hh := (h _).mpr ⟨w, hw, hr⟩
    simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, sinkCycle_infeasible] at hh
  · intro w hw hr
    have hh := (h _).mpr ⟨w, hw, hr⟩
    simp [integralFlowWithMultipliersDec, bitDecode_bitEncode, cycle_malformed] at hh
  · intro w hw hr
    have hh := (h []).mpr ⟨w, hw, hr⟩
    change (false : Bool) = true at hh
    contradiction

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers
