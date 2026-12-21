/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PluralityWeightedPricedBriberyDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PluralityWeightedPricedBriberyInstance) :
    pluralityWeightedPricedBriberyDec (bitEncode i) = true ↔
      WellFormed i ∧ PluralityWeightedPricedBriberyFeasible i := by
  simp [pluralityWeightedPricedBriberyDec, bitDecode_bitEncode]

/-- Two candidates, `p = 0`; a vote `1 0` of weight `2` and price `1`, a vote `0 1` of weight
`1` and price `1`; budget `k`. -/
private abbrev two (k : ℕ) : PluralityWeightedPricedBriberyInstance :=
  (2, 0, [([1, 0], 2, 1), ([0, 1], 1, 1)], k)

/-- Without bribery `1` leads with weight `2` to `1`. -/
example : weightedScore (two 0) (fun v => ((two 0).2.2.1.get v).1) 1 = 2 ∧
    weightedScore (two 0) (fun v => ((two 0).2.2.1.get v).1) 0 = 1 := by
  unfold weightedScore; decide

/-- Bribing the heavy voter, at price `1`, to vote `0 1` gives `p` weight `3`. -/
private theorem bribe_one : PluralityWeightedPricedBriberyFeasible (two 1) :=
  ⟨{(⟨0, by decide⟩ : Voter (two 1))}, by decide, fun _ => [0, 1], by decide, by decide,
    by unfold weightedScore; decide⟩

/-- With budget `0` no voter can be bribed, and `1` keeps its lead. -/
private theorem no_budget : ¬ PluralityWeightedPricedBriberyFeasible (two 0) := by
  rintro ⟨B, hB, P, -, hP, hs⟩
  have hBe : B = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
    have := (Finset.single_le_sum (f := fun v : Voter (two 0) => ((two 0).2.2.1.get v).2.2)
      (fun _ _ => Nat.zero_le _) hv).trans hB
    have h1 : ((two 0).2.2.1.get v).2.2 = 1 := by fin_cases v <;> rfl
    change ((two 0).2.2.1.get v).2.2 ≤ 0 at this
    omega
  subst hBe
  have : P = fun v => ((two 0).2.2.1.get v).1 := funext fun v => hP v (Finset.notMem_empty v)
  subst this
  have := hs 1 (by decide)
  revert this
  unfold weightedScore
  decide

/-- The decision problem accepts `two 1`. -/
example : pluralityWeightedPricedBriberyDec (bitEncode (two 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, bribe_one⟩

/-- It rejects the well-formed instance `two 0`. -/
example : WellFormed (two 0) ∧ pluralityWeightedPricedBriberyDec (bitEncode (two 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [pluralityWeightedPricedBriberyDec, bitDecode_bitEncode, no_budget]

/-- Malformed: a vote that lists only `0`, though bribing it to `0 1` lets `p` win. -/
example : PluralityWeightedPricedBriberyFeasible (2, 0, [([0], 1, 1)], 1) ∧
    ¬ WellFormed ((2, 0, [([0], 1, 1)], 1) : PluralityWeightedPricedBriberyInstance) :=
  ⟨⟨Finset.univ, by decide, fun _ => [0, 1], by decide, by decide,
    by unfold weightedScore; decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : pluralityWeightedPricedBriberyDec [true] = false := by
  have h : bitDecode (α := PluralityWeightedPricedBriberyInstance) [true] = none := rfl
  simp [pluralityWeightedPricedBriberyDec, h]

end MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery
