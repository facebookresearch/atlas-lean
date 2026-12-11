/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DescendingClock
import Mathlib.Tactic

/-! # Endpoint ties, nonmonotone calls, and private finite mixing

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264. The explicit history rules, tie and price-zero cases, singleton equilibrium and finite mixed payoff calculation below are proved here. -/

open Set Convexity Function MathlibExt.GameTheory.PotentialGame
open MathlibExt.GameTheory.MechanismDesign.DescendingClock

private def topPrice : Price 10 := ⟨10, by norm_num, le_rfl⟩
private def zeroPrice : Price 10 := ⟨0, le_rfl, by norm_num⟩
private def four : Price 10 := ⟨4, by norm_num, by norm_num⟩

-- The first bidder calls only at four, not below four. The second bidder calls at all
-- prices at or below four. The clock sees both at four and charges the first bidder four.
private def pulse : Set (Set ℝ) := {h | h = Icc 4 10}
private lemma calls_pulse (q : Price 10) : Icc (q : ℝ) 10 ∈ pulse ↔ q = four := by
  constructor
  · intro eq; change Icc (q : ℝ) 10 = Icc 4 10 at eq
    have hq : (q : ℝ) ∈ Icc 4 10 := eq ▸ (show (q : ℝ) ∈ Icc (q : ℝ) 10 from ⟨le_rfl, q.property.2⟩)
    have hf : (4 : ℝ) ∈ Icc (q : ℝ) 10 := eq.symm ▸ (show (4 : ℝ) ∈ Icc 4 10 by norm_num)
    exact Subtype.ext (le_antisymm hf.1 hq.1)
  · rintro rfl; rfl

example : run 10 ![pulse, (threshold four).val] = some (0, four) := by
  apply (run_eq_some _ _ _).mpr; refine ⟨rfl, ?_, fun _ h => (Fin.not_lt_zero _ h).elim⟩
  intro j q lt; fin_cases j
  · exact fun call => lt.ne' ((calls_pulse q).mp call)
  · exact fun call => lt.not_ge call.1

-- One bidder's raw rule accepts at every price below the cap, but never at the cap.
-- With a rival calling at the cap there is still a *joint* first event, won by the rival.
example : run 10 ![{h : Set ℝ | ∃ z ∈ h, z < 10}, (threshold topPrice).val] =
    some (1, topPrice) := by
  apply (run_eq_some _ _ _).mpr
  refine ⟨⟨le_rfl, le_rfl⟩, fun j q h => (h.not_ge q.property.2).elim, ?_⟩
  intro j h; fin_cases j
  · rintro ⟨z, hz, lt⟩; exact lt.not_ge hz.1
  · exact (lt_irrefl (1 : Fin 2) h).elim

-- Mandatory stopping includes the last clock tick at zero. A sole bidder with fixed value
-- seven cannot improve on paying zero; check both the sealed and the lifted clock games.
private lemma lone (b : Fin 1 → Price 10) : sealed b = (0, b 0) := by
  unfold sealed; rw [Subsingleton.elim (vickreyWinner (fun i => (b i : ℝ))) 0]

example : let b := fun _ : Fin 1 => zeroPrice
    IsPureNash (fun i t => -utility (fun _ => 7) i (run 10 (fun j => (t j).val))) (threshold ∘ b) ∧
    run 10 (fun i => (threshold (b i)).val) = some (0, zeroPrice) := by
  intro b; have h := sealed_lift (fun _ => 7) b
  refine ⟨h.2.1.mpr ?_, h.1.trans (congrArg some (lone b))⟩
  intro i a; have e : i = 0 := Subsingleton.elim _ _; subst i
  dsimp only; rw [lone b, lone (update b 0 a)]; simp [utility, b, zeroPrice, a.property.1]

-- A nondegenerate sealed lottery for one bidder: bids zero and four each with mass one half.
-- The lifted history lottery therefore pays two on average and yields utility five at value seven.
private noncomputable def halfBids : StdSimplex ℝ (Price 10) :=
  StdSimplex.duple zeroPrice four (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

example : let m := halfBids
    let ν := fun _ : Fin 1 => StdSimplex.map threshold m
    lotteryMean ν (fun t => utility (fun _ => 7) 0 (run 10 (fun j => (t j).val))) = 5 := by
  intro m ν; have em := mixed_equilibria (fun _ => 7) ν
  rw [em.1 (utility (fun _ => 7) 0)]
  have law : StdSimplex.map bid ∘ ν = fun _ => m := funext (fun _ => em.2.2 m)
  rw [law]; simp only [lotteryMean, lone, utility, Fin.cons_zero, ite_true]
  dsimp only [m, halfBids, StdSimplex.duple]; rw [Finsupp.sum_add_index] <;>
    simp [zeroPrice, four, add_mul]; ring
