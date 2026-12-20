/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SimultaneousEnglish
import Mathlib.Tactic

/-! # Public prefixes, absorbing sales and independent responses

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 16.2, p. 297 (additive values and dominance question). The quarter-price transcripts, rival receipts and utility, value-tie cases and restricted best-response checks below are constructed and proved here. -/

open MathlibExt.GameTheory MathlibExt.GameTheory.SimultaneousEnglish

private def a : Bool → ℝ := fun j => if j then 2 else 3
private def b : Bool → ℝ := fun _ => 2
private noncomputable def B := reactive b (7 / 4)
private def start : Bool → Lot := fun _ => .live

-- The same second bidder stays on both items at the opening, before it knows the answers.
-- A difference in the public first-round board changes its first-item answer one round later.
example : let u := round (cutoff a) B [] start (1 / 4)
    let d := round (yieldSecond a) B [] start (1 / 4)
    (∀ j, B [] start (1 / 4) j = true) ∧ u false = .live ∧ u true = .live ∧
      d false = .live ∧ d true = .sold true (1 / 4) ∧
      B [(1 / 4, u)] u (3 / 4) false = true ∧ B [(1 / 4, d)] d (3 / 4) false = false ∧
      round (yieldSecond a) B [(1 / 4, d)] d (3 / 4) false = .sold false (3 / 4) := by
  intro u d; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; cases j <;> norm_num [B, reactive, start, b]
  all_goals norm_num [u, d, SimultaneousEnglish.round, tick, cutoff, yieldSecond, B, reactive,
    start, a, b]

-- The truthful path sells the second item while the first stays open. Its final sale is
-- permanent even if both bidders would answer differently at a later announced price.
example : let s := fun j : Bool => if j then Lot.sold false (7 / 4) else Lot.live
    let u := round (cutoff a) B [] s (9 / 4)
    u false = .sold false (9 / 4) ∧ u true = .sold false (7 / 4) ∧
      (∀ A' B' : Plan, round A' B' [(9 / 4, u)] u 10 true = .sold false (7 / 4)) := by
  intro s u
  have first : u false = .sold false (9 / 4) := by
    norm_num [u, SimultaneousEnglish.round, tick, cutoff, B, reactive, a, b, s]
  have second : u true = .sold false (7 / 4) := by rfl
  exact ⟨first, second, fun A' B' => by unfold SimultaneousEnglish.round; rw [second]; rfl⟩

-- Check both valuations on the bundle and the second bidder's realized utility as well.
-- Total receipts decline from four to one, but goods still sell in both executions.
example : let ps : List ℝ := [1 / 4, 3 / 4, 5 / 4, 7 / 4, 9 / 4]
    let u := run (cutoff a) B [] start ps
    let d := run (yieldSecond a) B [] start ps
    a false + a true = 5 ∧ b false + b true = 4 ∧
      utility true b u = 0 ∧ utility true b d = 7 / 4 ∧
      (9 / 4 + 7 / 4 : ℝ) = 4 ∧ (3 / 4 + 1 / 4 : ℝ) = 1 := by
  intro ps u d; have h := exercise_witness
  have ua : u false = .sold false (9 / 4) := h.1.1
  have ub : u true = .sold false (7 / 4) := h.1.2
  have da : d false = .sold false (3 / 4) := h.2.1.1
  have db : d true = .sold true (1 / 4) := h.2.1.2
  norm_num [utility, Fintype.sum_bool, ua, ub, da, db, a, b]

-- With an independent opponent, quitting the second item cannot buy a discount on the first.
-- This holds even for replacements that can use the whole public transcript.
example (D : Plan) : let ps : List ℝ := [1 / 4, 3 / 4, 5 / 4, 7 / 4, 9 / 4]
    utility false a (run D (cutoff b) [] start ps) ≤
      utility false a (run (cutoff a) (cutoff b) [] start ps) := by
  intro ps; exact independent_response a (fun j p => decide (p ≤ b j)) ps
    (by norm_num [ps, List.pairwise_cons]) D

-- Equality with value stays; two exits leave an item unsold. An open item at the end of
-- an empty schedule is not spuriously allocated to a bidder at price zero.
example : cutoff a [] start 2 true = true ∧ tick 2 false false .live = .unsold ∧
    run (cutoff a) (cutoff b) [] start [] false = .unsold := by
  norm_num [cutoff, a, tick, run, start]

-- A non-cutoff rival can use its own item's transcript (for example, the parity of the
-- number of observed rounds). This still cannot make conceding another item beneficial.
example (D : Plan) (ps : List ℝ) (h : ps.Pairwise (· < ·)) :
    let reply := fun (j : Bool) (hist : List (ℝ × Lot)) (_ : Lot) (p : ℝ) =>
      decide ((j = true ∨ hist.length % 2 = 0) ∧ p ≤ (2 : ℝ))
    let R : Plan := fun hist s p j => reply j (hist.map fun z => (z.1, z.2 j)) (s j) p
    utility false a (run D R [] start ps) ≤ utility false a (run (cutoff a) R [] start ps) := by
  intro reply R; exact local_history_response a ps h reply D

-- The strict gain is not automatic for every choice of prices: on this schedule the
-- first bidder is indifferent between truth and yielding the second item at the start.
example : let b' : Bool → ℝ := fun _ => 3 / 2
    let R := reactive b' (3 / 2)
    let ps : List ℝ := [1 / 2, 3 / 2, 2]
    utility false a (run (yieldSecond a) R [] start ps) =
      utility false a (run (cutoff a) R [] start ps) := by
  intro b' R ps
  have h := cross_item_gain a b' (1 / 2) (3 / 2) (3 / 2) 2 [] (by norm_num) (by simp) rfl
    (fun j => by cases j <;> norm_num [a]) (fun _ => le_rfl) (by norm_num [b']) (by norm_num [a])
  apply sub_eq_zero.mp; exact h.2.2.1.trans (by norm_num [a])
