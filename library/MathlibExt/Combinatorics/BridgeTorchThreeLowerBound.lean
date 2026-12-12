/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchTwo
import MathlibExt.Combinatorics.BridgeTorchReturnInequality
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower bound for bridge schedules of capacity three -/

namespace MetaMathlibExt.BridgeTorchGeneralizations

open Finset

-- Put the cardinality term into the weight of each person on the left bank.
private def adjustedWeight (i : ℕ) : ℚ := bridgeWeight i - (i : ℚ) + 9 / 2

-- Subtract one share of 9/2 when the torch is on the left. The potential drops by
-- the sum of the crossing weights minus 9/2 on a forward move, and its negative on a return.
private def schedulePotential (L : Finset ℕ) (torchLeft : Bool) : ℚ :=
  (∑ i ∈ L, adjustedWeight i) - (if torchLeft then 9 / 2 else 0)

private theorem crossingWeight_bounds (A : Finset ℕ) (hne : A.Nonempty)
    (hc : A.card ≤ 3) (hpos : 0 ∉ A) :
    9 / 2 - ((A.sup id : ℕ) : ℚ) ≤ ∑ i ∈ A, adjustedWeight i ∧
      (∑ i ∈ A, adjustedWeight i) ≤ ((A.sup id : ℕ) : ℚ) + 9 / 2 := by
  have hmax : A.max' hne = A.sup id := (max'_eq_sup' A hne).trans (sup'_eq_sup hne id)
  have hreturn := bridgeWeight_return_inequality A hne hc hpos
  have hforward := bridgeWeight_local_inequality A hne hc hpos
  rw [hmax, sum_sub_distrib] at hreturn
  rw [hmax] at hforward
  simp only [adjustedWeight, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact ⟨by linarith only [hreturn], by linarith only [hforward]⟩

-- Each crossing pays for the drop in potential; a finished schedule has potential zero.
private theorem schedulePotential_le_cost {P L : Finset ℕ} {torchLeft : Bool}
    {σ : List (Finset ℕ)} (hP : 0 ∉ P) (hL : L ⊆ P)
    (hσ : bridgeScheduleFrom 3 P L torchLeft σ = true) :
    schedulePotential L torchLeft ≤ (scheduleCost σ : ℚ) := by
  induction σ generalizing L torchLeft with
  | nil =>
    have ⟨hLzero, htorch⟩ : L = ∅ ∧ torchLeft = false := by
      simpa [bridgeScheduleFrom] using hσ
    simp [hLzero, htorch, schedulePotential, scheduleCost]
  | cons A σ ih =>
    rw [show scheduleCost (A :: σ) = A.sup id + scheduleCost σ from rfl, Nat.cast_add]
    cases torchLeft <;>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hAP : A ⊆ P := hA.trans sdiff_subset
      have hdis : Disjoint L A := disjoint_left.mpr fun _ hi ha => (mem_sdiff.mp (hA ha)).2 hi
      have hrest := ih (union_subset hL hAP) htail
      have hreturn := (crossingWeight_bounds A hne hc fun h => hP (hAP h)).1
      simp only [schedulePotential, ↓reduceIte, sum_union hdis] at hrest
      simp only [schedulePotential, Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith only [hrest, hreturn]
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hrest := ih (sdiff_subset.trans hL) htail
      have hforward := (crossingWeight_bounds A hne hc fun h => hP (hL (hA h))).2
      simp only [schedulePotential, Bool.false_eq_true, ↓reduceIte, sub_zero] at hrest
      simp only [schedulePotential, ↓reduceIte]
      rw [← sum_sdiff (f := adjustedWeight) hA]
      linarith only [hrest, hforward]

private theorem initialPotential (n : ℕ) (hn : 7 ≤ n) :
    schedulePotential (Icc 1 n) true = (n : ℚ) ^ 2 / 6 + 2 * n - 11 / 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    simp only [schedulePotential, ↓reduceIte] at ih ⊢
    rw [sum_Icc_succ_top (by omega), adjustedWeight, bridgeWeight_of_seven_le _ (by omega)]
    push_cast
    linarith only [ih]

/-- **Lower bound for capacity-three schedules.** Let $n \ge 7$. Every bridge schedule of
capacity $3$ for the $n$ people $1, \dots, n$ (person $i$ crossing in time $i$) has total cost at
least $V(n) = n^2/6 + 2n - 11/2$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 17 (`jis-2026-26.5.6-prop-17`). -/
public theorem scheduleCost_three_lower_bound (n : ℕ) (hn : 7 ≤ n)
    (σ : List (Finset ℕ)) (hσ : IsBridgeSchedule 3 n σ) :
    (n : ℝ) ^ 2 / 6 + 2 * n - 11 / 2 ≤ scheduleCost σ := by
  have h := schedulePotential_le_cost (P := Icc 1 n) (L := Icc 1 n) (torchLeft := true)
    (by simp) Subset.rfl hσ
  rw [initialPotential n hn] at h
  simpa only [pow_two, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_ofNat] using Rat.cast_mono (K := ℝ) h

end MetaMathlibExt.BridgeTorchGeneralizations
