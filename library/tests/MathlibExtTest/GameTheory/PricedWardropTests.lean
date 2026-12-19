/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PricedWardrop

open MathlibExt.GameTheory.SelfishRouting
open Finset

-- Posted prices alone make both links too expensive: all demand can opt out.
example : IsPricedWardrop (fun _ : Fin 2 => fun _ => 0) (fun _ => 4) 2 3 (fun _ => 0) := by
  refine isPricedWardrop_iff.mpr ⟨fun _ => continuousOn_const, fun _ _ _ _ _ _ => le_rfl,
    by norm_num, fun _ => le_rfl, by norm_num, ?_, ?_⟩
  · intro i hi
    exact (lt_irrefl 0 hi).elim
  · rintro ⟨i, hi⟩
    norm_num at hi

-- The effective costs are 2 + 1 = 0 + 3 = 3. Two users transmit and one opts out at the tie.
example : IsPricedWardrop (fun _ : Fin 2 => id) ![1, 3] 3 3 ![2, 0] := by
  refine isPricedWardrop_iff.mpr ⟨fun _ => continuousOn_id, fun _ => monotone_id.monotoneOn _,
    ?_, ?_, by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i hi
    fin_cases i
    · constructor
      · intro j
        fin_cases j <;> norm_num
      · norm_num
    · norm_num at hi
  · rintro ⟨j, hj⟩
    fin_cases j <;> norm_num at hj

-- A strictly profitable, unused link rules out opting out with demand left over.
example : ¬ IsPricedWardrop (fun _ : Fin 1 => fun _ => 0) (fun _ => 2) 1 3 (fun _ => 0) := by
  intro h
  obtain ⟨_, _, _, _, _, _, hfull⟩ := isPricedWardrop_iff.mp h
  have htotal := hfull ⟨0, by norm_num⟩
  norm_num at htotal

-- Even with full demand, users will not pay 4 when the outside option costs 3.
example : ¬ IsPricedWardrop (fun _ : Fin 1 => fun _ => 0) (fun _ => 4) 1 3 (fun _ => 1) := by
  intro h
  obtain ⟨_, _, _, _, _, hused, _⟩ := isPricedWardrop_iff.mp h
  have hcap := (hused 0 (by norm_num)).2
  norm_num at hcap

-- Full demand and an affordable used link are not enough if another link is cheaper.
example : ¬ IsPricedWardrop (fun _ : Fin 2 => fun _ => 0) ![2, 0] 1 3 ![1, 0] := by
  intro h
  obtain ⟨_, _, _, _, _, hused, _⟩ := isPricedWardrop_iff.mp h
  have hcompare := (hused 0 (by norm_num)).1 1
  norm_num at hcompare

-- Negative flow and exceeding demand are each infeasible even when all costs tie at R.
example : ¬ IsPricedWardrop (fun _ : Fin 1 => fun _ => 0) (fun _ => 3) 1 3 (fun _ => -1) := by
  intro h
  have hnonneg := (isPricedWardrop_iff.mp h).2.2.2.1 0
  norm_num at hnonneg

example : ¬ IsPricedWardrop (fun _ : Fin 1 => fun _ => 0) (fun _ => 3) 1 3 (fun _ => 2) := by
  intro h
  have hdem := (isPricedWardrop_iff.mp h).2.2.2.2.1
  norm_num [Fin.sum_univ_one] at hdem

-- Zero demand is already fully served, even when transmission would be cheaper than opting out.
example : IsPricedWardrop (fun _ : Fin 1 => fun _ => 0) (fun _ => 0) 0 3 (fun _ => 0) := by
  refine isPricedWardrop_iff.mpr ⟨fun _ => continuousOn_const, fun _ _ _ _ _ _ => le_rfl,
    fun _ => le_rfl, fun _ => le_rfl, by simp, ?_, fun _ => by simp⟩
  intro i hi
  exact (lt_irrefl 0 hi).elim

-- With no real links the cost comparisons are vacuous and the outside option carries all demand.
example : IsPricedWardrop (fun _ : Fin 0 => id) (fun _ => 0) 2 3 (fun _ => 0) := by
  rw [isPricedWardrop_iff]
  simp

-- Negative prices are excluded even if the routing conditions alone would hold.
example : ¬ IsPricedWardrop (fun _ : Fin 1 => fun _ => 1) (fun _ => -1) 1 3 (fun _ => 1) := by
  intro h
  obtain ⟨_, _, hp, _⟩ := isPricedWardrop_iff.mp h
  have hprice := hp 0
  norm_num at hprice

-- Both links have effective cost 5, below R, and all three units of demand transmit.
example : IsPricedWardrop (fun _ : Fin 2 => id) ![3, 4] 3 8 ![2, 1] := by
  refine isPricedWardrop_iff.mpr ⟨fun _ => continuousOn_id, fun _ => monotone_id.monotoneOn _,
    ?_, ?_, by norm_num [Fin.sum_univ_two], ?_, fun _ => by norm_num [Fin.sum_univ_two]⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i _
    refine ⟨?_, ?_⟩
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num

-- The formulas count the 3 transmitted units. Gross value is 24, delay costs 2·2 + 1·1 = 5,
-- and payments are 3·2 + 4·1 = 10. Social surplus is 19, consumer surplus 9, and profit 10.
example : pricedSocialSurplus (fun _ : Fin 2 => id) 8 ![2, 1] = 19 ∧
    pricedConsumerSurplus (fun _ : Fin 2 => id) ![3, 4] 8 ![2, 1] = 9 ∧
    pricedProviderProfit ![3, 4] ![2, 1] = 10 := by
  rw [pricedSocialSurplus_eq, pricedConsumerSurplus_eq_sum, pricedProviderProfit_eq]
  norm_num [Fin.sum_univ_two]

-- Neither value, latency costs, nor payments are accrued by abstainers.
example : pricedSocialSurplus (fun _ : Fin 1 => fun _ => 7) 3 (fun _ => 0) = 0 ∧
    pricedConsumerSurplus (fun _ : Fin 1 => fun _ => 7) (fun _ => 4) 3 (fun _ => 0) = 0 ∧
    pricedProviderProfit (fun _ : Fin 1 => 4) (fun _ => 0) = 0 := by
  rw [pricedSocialSurplus_eq, pricedConsumerSurplus_eq_sum, pricedProviderProfit_eq]
  norm_num

-- A client can infer that every user transmits from a witnessed strict cost comparison.
example {ι : Type*} [Fintype ι] {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ} {x : ι → ℝ}
    (h : IsPricedWardrop ℓ p d R x) (i : ι) (hi : ℓ i (x i) + p i < R) : (∑ j, x j) = d := by
  obtain ⟨_, _, _, _, _, _, hfull⟩ := isPricedWardrop_iff.mp h
  exact hfull ⟨i, hi⟩
