/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProportionalApprovalVotingWinnerDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ProportionalApprovalVotingWinnerInstance) :
    proportionalApprovalVotingWinnerDec (bitEncode i) = true ↔
      WellFormed i ∧ ProportionalApprovalVotingWinnerFeasible i := by
  simp [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode]

/-- Two candidates, ballots `{0}` and `{1}`, committee size `k`, bound `a / b`. -/
private abbrev two (k a b : ℕ) : ProportionalApprovalVotingWinnerInstance :=
  (2, [[0], [1]], k, a, b)

/-- A committee of one candidate satisfies one agent: score `1`. -/
private theorem score_single (k a b : ℕ) (c : Fin 2) : pavScore (two k a b) {c} = 1 := by
  fin_cases c <;> simp [pavScore, Finset.filter_singleton, harmonic]

/-- Both candidates satisfy both agents: score `2`. -/
private theorem score_univ (k a b : ℕ) : pavScore (two k a b) Finset.univ = 2 := by
  have h0 : (Finset.univ.filter fun c : Fin 2 => (c : ℕ) ∈ [0]).card = 1 := by decide
  simp only [pavScore, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  erw [h0]
  norm_num [harmonic]

/-- With `k = 1` some committee reaches the bound `1`. -/
private theorem one_one : ProportionalApprovalVotingWinnerFeasible (two 1 1 1) :=
  ⟨{0}, rfl, by rw [score_single]; norm_num⟩

/-- With `k = 1` every committee scores `1 < 3 / 2`. -/
private theorem one_three_halves : ¬ ProportionalApprovalVotingWinnerFeasible (two 1 3 2) := by
  rintro ⟨W, hW, hs⟩
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hW
  rw [score_single] at hs
  norm_num at hs

/-- With `k = 2` the whole committee reaches `3 / 2`. -/
example : ProportionalApprovalVotingWinnerFeasible (two 2 3 2) :=
  ⟨Finset.univ, rfl, by rw [score_univ]; norm_num⟩

/-- The decision problem accepts `two 1 1 1`. -/
example : proportionalApprovalVotingWinnerDec (bitEncode (two 1 1 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_one⟩

/-- It rejects the well-formed instance `two 1 3 2`. -/
example : WellFormed (two 1 3 2) ∧
    proportionalApprovalVotingWinnerDec (bitEncode (two 1 3 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [proportionalApprovalVotingWinnerDec, bitDecode_bitEncode, one_three_halves]

/-- Malformed: the bound's denominator `0`, so `3 / 0 = 0` and any committee meets it. -/
example : ProportionalApprovalVotingWinnerFeasible (two 1 3 0) ∧ ¬ WellFormed (two 1 3 0) :=
  ⟨⟨{0}, rfl, by rw [score_single]; norm_num⟩, by unfold WellFormed; decide⟩

/-- Malformed: a ballot listing `0` twice, or a committee larger than the candidate set. -/
example : ¬ WellFormed ((2, [[0, 0]], 1, 1, 1) : ProportionalApprovalVotingWinnerInstance) ∧
    ¬ WellFormed (two 3 1 1) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : proportionalApprovalVotingWinnerDec [true] = false := by
  have h : bitDecode (α := ProportionalApprovalVotingWinnerInstance) [true] = none := rfl
  simp [proportionalApprovalVotingWinnerDec, h]

end MetaMathlibExt.Complexity.NPComplete.ProportionalApprovalVotingWinner
