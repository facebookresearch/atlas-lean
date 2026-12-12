/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionGrandBundle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
open Finset

/-! ### The factor `n` is attained for every `n` -/

/-- Bidder `i` wants only item `i`, at value `1`. -/
private def ownItem (n : ℕ) : Fin n → Finset (Fin n) → ℝ := fun i S => if i ∈ S then 1 else 0

private theorem ownItem_mono (n : ℕ) (i : Fin n) : Monotone (ownItem n i) := by
  intro S T hST
  unfold ownItem
  split_ifs with hS hT hT <;> first | exact absurd (hST hS) hT | exact le_rfl | norm_num

private theorem ownItem_norm (n : ℕ) (i : Fin n) : ownItem n i ∅ = 0 := by simp [ownItem]

/-- Whatever highest-bid rule is used, the mechanism's welfare is `1`: all goods go to one bidder,
which values them at `1`, and the others get nothing. Computed from the definitions. -/
private theorem ownItem_alg (n : ℕ) (w : (Fin n → ℝ) → Fin n) :
    ∑ i, ownItem n i (grandBundleAllocation w (ownItem n) i) = 1 := by
  simp only [grandBundleAllocation, ownItem]
  rw [Finset.sum_eq_single (w (grandBundleBids (ownItem n)))]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Giving each bidder its own item has welfare `n`. -/
private theorem ownItem_opt (n : ℕ) : ∑ i, ownItem n i {i} = n := by simp [ownItem]

private theorem ownItem_opt_feasible (n : ℕ) :
    Set.univ.PairwiseDisjoint (fun i : Fin n => ({i} : Finset (Fin n))) :=
  fun _ _ _ _ hij => disjoint_singleton.2 hij

/-- The guarantee `OPT ≤ n · ALG` holds with equality on this profile, so no smaller factor is
valid for this mechanism. -/
example (n : ℕ) (w : (Fin n → ℝ) → Fin n) :
    ∑ i, ownItem n i {i} =
      Fintype.card (Fin n) * ∑ i, ownItem n i (grandBundleAllocation w (ownItem n) i) := by
  rw [ownItem_opt, ownItem_alg, Fintype.card_fin, mul_one]

/-- The general theorem applied to the same profile. -/
example (n : ℕ) {w : (Fin n → ℝ) → Fin n} (hw : ∀ (t : Fin n → ℝ) (j : Fin n), t j ≤ t (w t)) :
    ∑ i, ownItem n i {i} ≤
      Fintype.card (Fin n) * ∑ i, ownItem n i (grandBundleAllocation w (ownItem n) i) :=
  welfare_le_card_mul_grandBundleWelfare hw (ownItem_mono n) (ownItem_norm n) _

/-- A highest-bid rule exists on `Fin 3`, so the hypothesis of the theorems is satisfiable. -/
example : ∃ w : (Fin 3 → ℝ) → Fin 3, ∀ (t : Fin 3 → ℝ) (j : Fin 3), t j ≤ t (w t) :=
  exists_highestBidder

/-! ### Two bidders, two goods: payments and a profitable-looking lie -/

/-- Ties go to bidder `1`. -/
private noncomputable def winner2 (t : Fin 2 → ℝ) : Fin 2 := if t 0 ≤ t 1 then 1 else 0

private theorem winner2_highest (t : Fin 2 → ℝ) (j : Fin 2) : t j ≤ t (winner2 t) := by
  unfold winner2
  fin_cases j <;> split_ifs with h <;> simp_all; linarith

/-- Bidder `0` wants item `0` at `5`; bidder `1` wants both items at `8`. -/
private def market : Fin 2 → Finset (Fin 2) → ℝ :=
  ![fun S => if 0 ∈ S then 5 else 0, fun S => if S = univ then 8 else 0]

private theorem market_bids : grandBundleBids market = ![5, 8] := by
  funext i; fin_cases i <;> simp [grandBundleBids, market]

private theorem market_winner : winner2 (grandBundleBids market) = 1 := by
  rw [market_bids]; norm_num [winner2]

example : grandBundleAllocation winner2 market 1 = univ := by
  simp [grandBundleAllocation, market_winner]

example : grandBundleAllocation winner2 market 0 = ∅ := by
  simp [grandBundleAllocation, market_winner]

private theorem erase_one : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- The winner pays the losing grand-bundle bid `5`. -/
private theorem market_payment : grandBundlePayment winner2 market 1 = 5 := by
  unfold grandBundlePayment
  unfold MathlibExt.GameTheory.MechanismDesign.VCG.secondPricePayment
  simp only [market_winner, ↓reduceIte]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rw [erase_one, mem_singleton] at hj
    subst hj; simp [market_bids]
  · have h0 : (0 : Fin 2) ∈ (univ : Finset (Fin 2)).erase 1 := by decide
    exact le_trans (by simp [market_bids]) (le_sup' (grandBundleBids market) h0)

example : grandBundleUtility winner2 market market 1 = 3 := by
  unfold grandBundleUtility grandBundleAllocation
  rw [market_payment, market_winner]
  norm_num [market]

/-- Bidder `0` overbids `9` for item `0`, now wins everything and pays `8`: its true utility
falls from `0` to `5 - 8 = -3`. -/
private def lie : Finset (Fin 2) → ℝ := fun S => if 0 ∈ S then 9 else 0

private theorem lie_bids : grandBundleBids (Function.update market 0 lie) = ![9, 8] := by
  funext i; fin_cases i <;> simp [grandBundleBids, market, lie, Function.update]

private theorem lie_winner : winner2 (grandBundleBids (Function.update market 0 lie)) = 0 := by
  rw [lie_bids]; norm_num [winner2]

private theorem erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

/-- Picking a bidder below the highest bid can give it negative utility, even when reports
are truthful and normalized: bidder `0` receives value `5` but pays the competing bid `8`. -/
example : grandBundleUtility (fun _ => 0) market market 0 = -3 := by
  have hp : grandBundlePayment (fun _ => 0) market 0 = 8 := by
    unfold grandBundlePayment MathlibExt.GameTheory.MechanismDesign.VCG.secondPricePayment
    simp [erase_zero, market_bids]
  rw [grandBundleUtility, hp]
  norm_num [grandBundleAllocation, market]

/-- The actual highest-bid rule satisfies the individual-rationality guarantee. -/
example (i : Fin 2) : 0 ≤ grandBundleUtility winner2 market market i := by
  apply grandBundleUtility_nonneg winner2_highest
  fin_cases i <;> simp [market, show (∅ : Finset (Fin 2)) ≠ univ by decide]

private theorem lie_payment : grandBundlePayment winner2 (Function.update market 0 lie) 0 = 8 := by
  unfold grandBundlePayment
  unfold MathlibExt.GameTheory.MechanismDesign.VCG.secondPricePayment
  simp only [lie_winner, ↓reduceIte]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rw [erase_zero, mem_singleton] at hj
    subst hj; simp [lie_bids]
  · have h1 : (1 : Fin 2) ∈ (univ : Finset (Fin 2)).erase 0 := by decide
    exact le_trans (by simp [lie_bids])
      (le_sup' (grandBundleBids (Function.update market 0 lie)) h1)

example : grandBundleUtility winner2 market (Function.update market 0 lie) 0 = -3 := by
  unfold grandBundleUtility grandBundleAllocation
  rw [lie_payment, lie_winner]
  norm_num [market]

example : grandBundleUtility winner2 market market 0 = 0 := by
  unfold grandBundleUtility grandBundlePayment
  unfold MathlibExt.GameTheory.MechanismDesign.VCG.secondPricePayment grandBundleAllocation
  rw [market_winner]
  norm_num [market]

/-! ### Only grand-bundle values are read -/

/-- A profile that differs from `market` on smaller bundles, but not on the grand bundle. -/
private def market' : Fin 2 → Finset (Fin 2) → ℝ :=
  ![fun S => if S = univ then 5 else 0, fun S => if S = univ then 8 else 0]

example : grandBundleAllocation winner2 market = grandBundleAllocation winner2 market' ∧
    grandBundlePayment winner2 market = grandBundlePayment winner2 market' :=
  grandBundle_congr winner2 fun i => by fin_cases i <;> simp [market, market']

example : market 0 {0} ≠ market' 0 {0} := by
  simp [market, market']
