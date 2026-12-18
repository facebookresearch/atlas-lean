/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP

/-!
# DISCRETE TIME-COST TRADEOFF NP membership tests

The tests decide a project of two activities in a chain, which meets the due date `3` within the
budget `8` but not within the budget `6`, a project with no activities and an undecodable bit
string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

-- Two activities, the first preceding the second, with alternatives `(time, cost)` `(1, 5), (2, 3)`
-- and `(1, 4), (3, 1)`, due date `3` and budget `b`.
private def twoChain (b : ℕ) : DiscreteTimeCostTradeoffInstance :=
  (2, [(0, 1)], [[(1, 5), (2, 3)], [(1, 4), (3, 1)]], 3, b)

-- Budget `8`: the slower first alternative and the faster second one finish at time `3` for cost
-- `3 + 4 = 7`.
private theorem twoChain_eight_accepted :
    discreteTimeCostTradeoffDec (bitEncode (twoChain 8)) = true := by
  classical
  simp only [discreteTimeCostTradeoffDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed twoChain; decide, fun v => if v = 0 then 1 else 0, ?_,
    ⟨fun v => if v = 0 then 0 else 2, ?_, ?_⟩, ?_⟩
  · intro v (hv : v < 2)
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    all_goals decide
  · intro a ha
    obtain rfl := List.mem_singleton.1 ha
    decide
  · intro v (hv : v < 2)
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    all_goals decide
  · decide

-- Budget `6`: meeting the due date needs the faster second alternative (cost `4`), and then the
-- first activity costs at least `3`.
private theorem twoChain_six_rejected :
    discreteTimeCostTradeoffDec (bitEncode (twoChain 6)) = false := by
  classical
  simp only [discreteTimeCostTradeoffDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, hσ, ⟨S, harc, hdue⟩, hcost⟩
  have h₀ := hσ 0 (by decide)
  have h₁ := hσ 1 (by decide)
  have ha := harc (0, 1) (List.mem_singleton_self _)
  have hd := hdue 1 (by decide)
  simp only [twoChain, alternatives, time, cost, Finset.sum_range_succ, Finset.sum_range_zero]
    at h₀ h₁ ha hd hcost
  simp at h₀ h₁
  obtain e₀ | e₀ : σ 0 = 0 ∨ σ 0 = 1 := by omega
  all_goals obtain e₁ | e₁ : σ 1 = 0 ∨ σ 1 = 1 := by omega
  all_goals simp [e₀, e₁] at ha hd hcost
  all_goals omega

-- A project with no activities is a yes-instance: its empty realization costs nothing.
example : discreteTimeCostTradeoffDec
    (bitEncode ((0, [], [], 0, 0) : DiscreteTimeCostTradeoffInstance)) = true := by
  classical
  simp only [discreteTimeCostTradeoffDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
    ⟨fun _ => 0, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    by simp⟩

example : discreteTimeCostTradeoffDec [true] = false := by
  have hd : bitDecode (α := DiscreteTimeCostTradeoffInstance) [true] = none := rfl
  simp [discreteTimeCostTradeoffDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoChain 8)).length ∧
      R (bitEncode (twoChain 8), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoChain 6)).length →
      R (bitEncode (twoChain 6), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := discreteTimeCostTradeoff_mem_NP
  refine ⟨p, R, hR, (h _).mp twoChain_eight_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (twoChain 6), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoChain_six_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP
