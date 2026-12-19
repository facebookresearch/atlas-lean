/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns
import all MathlibExt.Combinatorics.BridgeTorchTwo

/-! # A crossing-statistic lower bound for two-person bridge schedules -/

open Finset

namespace MetaMathlibExt.BridgeTorchGeneralizations

-- Keep the potential natural-valued; the signed correction is needed only in the conclusion.
private def tripWeight (i : ℕ) : ℕ :=
  if i ≤ 2 then 6 - i else (i + 1) / 2 + 3

private theorem tripWeight_forward {A : Finset ℕ} (hne : A.Nonempty) (hc : A.card ≤ 2)
    (hpos : ∀ i ∈ A, 0 < i) :
    (∑ i ∈ A, tripWeight i) + 3 * (if A.card = 1 then 1 else 0) ≤
      A.sup id + 6 + (if 1 ∈ A then 1 else 0) := by
  have hp := card_pos.mpr hne
  rcases (show A.card = 1 ∨ A.card = 2 by omega) with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have hi := hpos i (mem_singleton_self _)
    simp [tripWeight]
    split_ifs <;> omega
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have hi := hpos i (mem_insert_self _ _)
    have hj := hpos j (mem_insert_of_mem (mem_singleton_self _))
    simp [hij, tripWeight, sup_insert, max_def]
    split_ifs <;> omega

private theorem tripWeight_return {A : Finset ℕ} (hne : A.Nonempty) (hc : A.card ≤ 2) :
    6 + 4 * (if A.card = 2 then 1 else 0) ≤ (∑ i ∈ A, tripWeight i) + A.sup id := by
  have hp := card_pos.mpr hne
  rcases (show A.card = 1 ∨ A.card = 2 by omega) with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    simp [tripWeight]
    split_ifs <;> omega
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    simp [hij, tripWeight, sup_insert, max_def]
    split_ifs <;> omega

private theorem lemmaSeven_forward_cons (A : Finset ℕ) (σ : List (Finset ℕ)) :
    forwardCrossings (A :: σ) = A :: returnCrossings σ := by
  cases σ <;> rfl

private theorem lemmaSeven_count_cons {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).countP p = l.countP p + (if p a then 1 else 0) := by
  by_cases h : p a = true <;> simp [h]

private theorem lemmaSeven_return_cons (A : Finset ℕ) (σ : List (Finset ℕ)) :
    returnCrossings (A :: σ) = forwardCrossings σ := rfl

private theorem tripWeight_remaining {P L : Finset ℕ} {side : Bool} {σ : List (Finset ℕ)}
    (hP : 0 ∉ P) (hL : L ⊆ P) (hσ : bridgeScheduleFrom 2 P L side σ = true) :
    (∑ i ∈ L, tripWeight i) +
        4 * ((if side then returnCrossings σ else forwardCrossings σ).countP
          fun A => decide (A.card = 2)) +
        3 * ((if side then forwardCrossings σ else returnCrossings σ).countP
          fun A => decide (A.card = 1)) ≤
      scheduleCost σ + (if side then 6 else 0) +
        ((if side then forwardCrossings σ else returnCrossings σ).countP
          fun A => decide (1 ∈ A)) := by
  induction σ generalizing L side with
  | nil =>
    simp [bridgeScheduleFrom] at hσ
    simp [hσ.1, scheduleCost, returnCrossings, forwardCrossings]
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hdis : Disjoint L A := disjoint_left.mpr fun _ hi ha ↦ (mem_sdiff.mp (hA ha)).2 hi
      have hh := ih (union_subset hL (hA.trans sdiff_subset)) htail
      rw [sum_union hdis] at hh
      have hr := tripWeight_return hne hc
      simp only [scheduleCost, List.map_cons, List.sum_cons, lemmaSeven_forward_cons,
        lemmaSeven_return_cons, lemmaSeven_count_cons, decide_eq_true_eq, Bool.false_eq_true,
        ↓reduceIte, add_zero] at hh ⊢
      omega
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hh := ih (sdiff_subset.trans hL) htail
      have hf := tripWeight_forward hne hc fun i hi ↦ Nat.pos_of_ne_zero fun e ↦ hP (e ▸ hL (hA hi))
      rw [← sum_sdiff (f := tripWeight) hA]
      simp only [scheduleCost, List.map_cons, List.sum_cons, lemmaSeven_forward_cons,
        lemmaSeven_return_cons, lemmaSeven_count_cons, decide_eq_true_eq, Bool.false_eq_true,
        ↓reduceIte, add_zero] at hh ⊢
      omega

private theorem tripWeight_sum (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ Icc 1 n, tripWeight i) = totalWeight n + (n+1)/2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have e (f : ℕ → ℕ) : (∑ i ∈ Icc 1 (n+1), f i) = (∑ i ∈ Icc 1 n, f i) + f (n+1) := by
      rw [sum_Icc_succ_top (b := n) (by omega)]
    have ef : tripWeight (n+1) = (n+1+1)/2 + 3 := by
      simp [tripWeight, show ¬ n + 1 ≤ 2 by omega]
    have eg : weight (n+1) = (n+1)/2 + 3 := by
      simp [weight, show ¬ n + 1 ≤ 2 by omega]
    unfold totalWeight at ih ⊢
    rw [e tripWeight, e weight, ih, ef, eg]
    omega

/-- **Lower bound for capacity-two schedules.** Let $n \ge 3$ and let $T(n)$ be the optimal
crossing time of the $n$ people $1, \dots, n$ (person $i$ crossing in time $i$) on a bridge of
capacity $2$. Let $\sigma$ be a bridge schedule of capacity $2$ for these people in which person
$1$ takes part in exactly $a$ forward moves, exactly $m$ returns carry two people and exactly $s$
forward moves carry one person. Then the total cost of $\sigma$ is at least
$T(n) + \lceil n/2 \rceil - a + 4m + 3s$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Lemma 7 (`jis-2026-26.5.6-lem-7`). -/
public theorem scheduleCost_two_lower_bound (n : ℕ) (hn : 3 ≤ n) (σ : List (Finset ℕ))
    (hσ : IsBridgeSchedule 2 n σ) :
    (bridgeTime 2 n : ℤ) + ((n + 1) / 2 : ℕ) -
        ((forwardCrossings σ).countP fun A => decide (1 ∈ A) : ℕ) +
        4 * ((returnCrossings σ).countP fun A => decide (A.card = 2) : ℕ) +
        3 * ((forwardCrossings σ).countP fun A => decide (A.card = 1) : ℕ) ≤
      scheduleCost σ := by
  have hh := tripWeight_remaining (L := Icc 1 n) (P := Icc 1 n) (side := true) (σ := σ)
    (by simp) Subset.rfl hσ
  simp only [↓reduceIte] at hh
  rw [tripWeight_sum n (by omega), ← bridgeTime_add_five n (by omega)] at hh
  omega

end MetaMathlibExt.BridgeTorchGeneralizations
