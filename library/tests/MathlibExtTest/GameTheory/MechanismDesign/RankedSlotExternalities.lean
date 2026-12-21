/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RankedSlotExternalities
import Mathlib.Tactic

/-! # Removed bidders, tied rates, and changes of rank

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3), p. 275, §15.5.2, p. 277, and Exercise 15.5, p. 286. The removed-bidder welfare vectors, same-rate and zero-rate boundary cases, and bid-seven receipts are computed and proved here. -/

open MathlibExt.GameTheory.RankedSlots Finset Function

private noncomputable def rates : Fin 4 → ℝ := ![8 / 100, 3 / 100, 1 / 100, 0]
private def vals : Fin 4 → ℝ := ![10, 8, 2, 1]

-- Remove each labelled bidder. Compare the actual maximum remaining surplus against the
-- original surplus of the other three; their difference must recover the impression charge.
example (i : Fin 4) : let o := vals ∘ i.succAbove
    IsGreatest (Set.range (fun σ : Equiv.Perm (Fin 3) => ∑ j, rates j.castSucc * o (σ j)))
      (![71 / 100, 87 / 100, 105 / 100, 106 / 100] i) ∧
    (∑ j, rates (i.succAbove j) * o j) = ![26 / 100, 82 / 100, 104 / 100, 106 / 100] i := by
  let o := vals ∘ i.succAbove
  have hc : Antitone rates := by intro j t h; fin_cases j <;> fin_cases t <;> norm_num [rates] at *
  have hv : Antitone vals := by intro j t h; fin_cases j <;> fin_cases t <;> norm_num [vals] at *
  have ho := hv.comp_monotone (Fin.strictMono_succAbove i).monotone
  have best := (ranked_externality rates o hc ho i).1
  dsimp only; constructor
  · convert best using 1; fin_cases i <;>
      norm_num [vcg, Fin.sum_univ_three, o, rates, vals, Fin.succAbove, Function.comp]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, rates, vals, Fin.succAbove, Function.comp]

-- Two equal rates: displacement between the first two positions imposes no cost; hence
-- truthful VCG can be strictly cheaper than GSP for a tied-rate winner on the same bids.
example : let c : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let o : Fin 2 → ℝ := ![9, 3]
    vcg c o 0 = 3 / 2 ∧ vcg c o 1 = 3 / 2 ∧ c 0 * gsp o 0 = 9 / 2 := by
  norm_num [vcg, gsp, Fin.sum_univ_two]

-- A zero-rate slot can have a positive next bid and yet neither mechanism takes any money.
example : let c : Fin 3 → ℝ := ![1, 0, 0]
    let o : Fin 2 → ℝ := ![9, 3]
    vcg c o 1 = 0 ∧ gsp o 1 = 3 ∧ c 1 * gsp o 1 = 0 ∧ vcg c o 2 = 0 := by
  norm_num [vcg, gsp, Fin.sum_univ_two]

-- After the bidder of value ten reports seven instead, compute *all* new GSP click prices
-- in slot order, including the price paid by the rival that moves to first place.
example : let b := update vals 0 7
    let σ := Tuple.sortDesc b
    (∀ i : Fin 4, gsp ((b ∘ σ) ∘ i.succAbove) i = ![7, 2, 1, 0] i) ∧
      (∑ i : Fin 4, rates i * gsp ((b ∘ σ) ∘ i.succAbove) i) = 63 / 100 := by
  intro b σ
  have eq : σ = Equiv.swap 0 1 := exercise_gsp_incentives.2.2.1
  have prices (i : Fin 4) : gsp ((b ∘ σ) ∘ i.succAbove) i = ![7, 2, 1, 0] i := by
    rw [eq]; fin_cases i <;>
      norm_num [b, vals, gsp, Fin.succAbove, Function.comp, Equiv.swap_apply_def]
  refine ⟨prices, ?_⟩; simp_rw [prices]; norm_num [Fin.sum_univ_four, rates]
