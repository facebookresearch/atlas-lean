/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ProfitExtractorThreshold
import Mathlib.Tactic

/-! # A tie at the critical bid and a group-size jump

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.8, p. 286 and Definition 15.6.5, p. 281. The bid profiles, jumps in sale size, counterfactual offers on failure and zero-boundary tests below are proved here. -/

open MathlibExt.GameTheory.MechanismDesign.DigitalGoods
open MathlibExt.GameTheory.MechanismDesign.DigitalGoods.Extractor Finset Function

private def bids : Fin 3 → ℝ := ![6, 6, 0]

private lemma buyers (b : Fin 3 → ℝ) (p : ℝ) : winners b p =
    (if p ≤ b 0 then 1 else 0) + (if p ≤ b 1 then 1 else 0) + (if p ≤ b 2 then 1 else 0) := by
  rw [← Nat.cast_inj (R := ℝ), winners_eq_sum, Fin.sum_univ_three]; push_cast; rfl

-- No cutoff at an infeasible smaller size: three bidders of value four can pay twelve
-- together although no single bidder and no pair of bidders can do so.
example : group 12 (fun _ : Fin 3 => (4 : ℝ)) = 3 ∧
    winners (fun _ : Fin 3 => (4 : ℝ)) 6 = 0 ∧ winners (fun _ : Fin 3 => (4 : ℝ)) 12 = 0 := by
  norm_num [group, Nat.findGreatest, buyers]

-- Initially the two legacy buyers pay six. The third bidder is offered four, not six.
-- Crossing that exact boundary lowers the price the original pair pays, too.
example : group 12 bids = 2 ∧ sale 12 bids 0 = some 6 ∧ sale 12 bids 1 = some 6 ∧
    sale 12 bids 2 = none ∧ offer 12 bids 2 = 4 ∧
    group 12 (update bids 2 4) = 3 ∧ (∀ i, sale 12 (update bids 2 4) i = some 4) := by
  have K : group 12 (update bids 2 4) = 3 := by norm_num [group, Nat.findGreatest, buyers, bids]
  have g : group 12 bids = 2 := by norm_num [group, Nat.findGreatest, buyers, bids]
  refine ⟨g, ?_, ?_, ?_, ?_, K, ?_⟩
  · simp only [sale, g]; norm_num [bids]
  · simp only [sale, g]; norm_num [bids]
  · simp only [sale, g]; norm_num [bids]
  · norm_num [offer, group, Nat.findGreatest, buyers, bids]
  · intro i; simp only [sale, K]; fin_cases i <;> norm_num [bids, update]

-- A failed extraction can give different bidders different counterfactual offers.
example : group 13 bids = 0 ∧ (∀ i, sale 13 bids i = none) ∧
    offer 13 bids 0 = 13 ∧ offer 13 bids 2 = 13 / 3 := by
  have g : group 13 bids = 0 := by norm_num [group, Nat.findGreatest, buyers, bids]
  refine ⟨g, fun i => by simp [sale, g], ?_, ?_⟩ <;>
    norm_num [offer, group, Nat.findGreatest, buyers, bids]

-- Free allocation distinguishes an allocated zero bid from no trade. The empty market
-- has no customer even when zero is feasible as a revenue target.
example : sale 0 (fun _ : Fin 3 => (0 : ℝ)) 2 = some 0 ∧
    group 0 (fun _ : Fin 0 => (0 : ℝ)) = 0 ∧ group 50 (fun _ : Fin 0 => (0 : ℝ)) = 0 := by
  refine ⟨(revenue_certificate (T := 0) le_rfl _).2.2 rfl (fun _ => le_rfl) |>.2 2, ?_⟩
  simp [group]

-- Crossing the third bidder's offer in either direction has a strict cost away from the
-- boundary. Reporting exactly the offer wins, but true value exactly equal to it is indifferent.
example : let M := mechanism (I := Fin 3) 12
    M.utility 2 5 (update bids 2 3) = 0 ∧ M.utility 2 5 (update bids 2 5) = 1 ∧
    M.utility 2 3 (update bids 2 4) = -1 ∧ M.utility 2 4 (update bids 2 4) = 0 := by
  have h := (incentives (I := Fin 3) (T := 12) (by norm_num)).2.2.2 bids 2
  have price : offer 12 bids 2 = 4 := by norm_num [offer, group, Nat.findGreatest, buyers, bids]
  dsimp only; rw [(h 5 3).1, (h 5 5).1, (h 3 4).1, (h 4 4).1, price]; norm_num
