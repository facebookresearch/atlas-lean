/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RandomSamplingOptimalPrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.RandomSamplingOptimalPrice

open Finset
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RandomSampling
open MathlibExt.GameTheory.MechanismDesign.DigitalGoods

open scoped ENNReal

/-! The sampling law, including both realizations with an empty side. -/

example (S : Finset (Fin 2)) : uniformRealization S = (4 : ℝ≥0∞)⁻¹ := by
  change ((Fintype.card (Finset (Fin 2)) : ℝ≥0∞))⁻¹ = _
  rw [Fintype.card_finset, Fintype.card_fin]
  norm_num

/-! The frontier profile `(10, 3)`: exactly a quarter of `F⁽²⁾`. -/

example : expectedRevenue ![(10 : ℝ), 3] = 3 / 2 := by
  rw [expectedRevenue_fin_two]
  norm_num

example : 4 * expectedRevenue ![(10 : ℝ), 3] = F2 ![(10 : ℝ), 3] :=
  (expectedRevenue_of_lt (by norm_num) (by norm_num)).2

-- The order of the bids does not matter.
example : expectedRevenue ![(3 : ℝ), 10] = 3 / 2 := by
  rw [expectedRevenue_fin_two]
  norm_num

/-! Ties and boundaries. -/

-- Equal bids: each split sells both copies at the common bid, expectation `5`, half of `F⁽²⁾`.
example : expectedRevenue ![(5 : ℝ), 5] = 5 := (expectedRevenue_of_eq (by norm_num)).1
example : F2 ![(5 : ℝ), 5] = 10 := by
  rw [(expectedRevenue_of_eq (y := 5) (by norm_num)).2, (expectedRevenue_of_eq (by norm_num)).1]
  norm_num

-- With bids `(7, 0)`, both expected revenue and `F⁽²⁾` are zero.
example : expectedRevenue ![(7 : ℝ), 0] = 0 := by
  rw [expectedRevenue_fin_two]
  norm_num

-- The empty sample posts no price: with everybody on one side, nobody buys.
example : revenue (∅ : Finset (Fin 2)) ![10, 3] = 0 := by
  simp [revenue, pay, facedPrice]

example : revenue (univ : Finset (Fin 2)) ![10, 3] = 0 := by
  simp [revenue, pay, facedPrice]

-- Sample-revenue ties go to the largest price: `(4, 2)` earns `4` at both `4` and `2`.
example : samplePrice ({0, 1} : Finset (Fin 2)) ![4, 2] = some 4 := by
  have hrev (p : ℝ) : sampleRevenue ({0, 1} : Finset (Fin 2)) ![4, 2] p =
      p * ((if p ≤ 4 then 1 else 0) + (if p ≤ 2 then 1 else 0)) := by
    classical
    unfold sampleRevenue
    rw [filter_insert, filter_singleton]
    by_cases h4 : p ≤ 4 <;> by_cases h2 : p ≤ 2 <;> norm_num [h4, h2]
  obtain ⟨p, hp⟩ := samplePrice_isSome ![(4 : ℝ), 2] (insert_nonempty (0 : Fin 2) {1})
  have hg := samplePrice_isGreatest hp
  have h4 : (4 : ℝ) ∈ optimalPrices ({0, 1} : Finset (Fin 2)) ![4, 2] := by
    refine mem_optimalPrices.mpr ⟨by simp, fun q hq => ?_⟩
    simp only [image_insert, image_singleton, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> rw [hrev, hrev] <;> norm_num
  have hle : p ≤ 4 := by
    obtain ⟨j, hj, rfl⟩ := samplePrice_mem hp
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num
  rw [hp, le_antisymm hle (hg.2 h4)]

/-! Signed bids: receipts are not floored at zero, unlike the benchmark. -/

example : revenue ({0} : Finset (Fin 2)) ![-1, -1] = -2 ∧
    revenue ({1} : Finset (Fin 2)) ![-1, -1] = -2 := by
  have h0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have h1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  norm_num [revenue, Fin.sum_univ_two, pay, facedPrice, h0, h1]

example : expectedRevenue ![(-1 : ℝ), -1] = -1 ∧ F2 ![(-1 : ℝ), -1] = 0 ∧
    ¬ F2 ![(-1 : ℝ), -1] ≤ 4 * expectedRevenue ![(-1 : ℝ), -1] := by
  have hrev : expectedRevenue ![(-1 : ℝ), -1] = -1 := by
    rw [expectedRevenue_fin_two]
    norm_num
  have hw : (winners ![(-1 : ℝ), -1] (-1) : ℝ) = 2 := by
    rw [winners_eq_sum, Fin.sum_univ_two]
    norm_num
  have hF : F2 ![(-1 : ℝ), -1] = 0 := by
    apply benchmark_eq_of le_rfl _ (Or.inl rfl)
    intro i _
    fin_cases i <;>
      (change priceRevenue ![(-1 : ℝ), -1] (-1) ≤ 0; rw [priceRevenue, hw]; norm_num)
  exact ⟨hrev, hF, by rw [hrev, hF]; norm_num⟩

-- Zero-bid normalization does not extend to signed reports.
example : facedPrice ({0} : Finset (Fin 2)) ![0, -1] 0 = some (-1) ∧
    alloc ({0} : Finset (Fin 2)) ![0, -1] 0 = 1 ∧
    pay ({0} : Finset (Fin 2)) ![0, -1] 0 = -1 := by
  have h : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  simp [alloc, pay, facedPrice, h]

/-! Realized utilities, through the mechanism of each realization. -/

-- Bidder `0` with value `10` is offered `3` whenever it is split from bidder `1`.
example : (mechanism ({0} : Finset (Fin 2))).utility 0 10 ![10, 3] = 7 := by
  have h : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  change 10 * alloc ({0} : Finset (Fin 2)) _ 0 - pay ({0} : Finset (Fin 2)) _ 0 = 7
  simp [alloc, pay, facedPrice, h]
  norm_num

example : (mechanism (∅ : Finset (Fin 2))).utility 0 10 ![10, 3] = 0 := by
  simp [QuasilinearMechanism.utility, mechanism, alloc, pay, facedPrice]

-- Underbidding below the offered price loses the sale: utility `0 < 7`.
example : (mechanism ({0} : Finset (Fin 2))).utility 0 10 ![2, 3] = 0 := by
  have h : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  change 10 * alloc ({0} : Finset (Fin 2)) _ 0 - pay ({0} : Finset (Fin 2)) _ 0 = 0
  simp [alloc, pay, facedPrice, h]
  norm_num

-- Bidder `1` with value `3` is offered `10` and never buys.
example : (mechanism ({0} : Finset (Fin 2))).utility 1 3 ![10, 3] = 0 := by
  change 3 * alloc ({0} : Finset (Fin 2)) _ 1 - pay ({0} : Finset (Fin 2)) _ 1 = 0
  simp [alloc, pay, facedPrice]
  norm_num

-- Three bidders, `S = {0}`: the sample `{1, 2}` with bids `4, 4` prices at `4`; bidder `0` buys.
example : revenue ({0} : Finset (Fin 3)) ![9, 4, 4] = 4 := by
  have hc : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hp : samplePrice ({1, 2} : Finset (Fin 3)) ![9, 4, 4] = some 4 := by
    obtain ⟨p, hp⟩ := samplePrice_isSome ![(9 : ℝ), 4, 4] (insert_nonempty (1 : Fin 3) {2})
    obtain ⟨j, hj, rfl⟩ := samplePrice_mem hp
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact hp
  rw [revenue, Fin.sum_univ_three]
  simp [pay, facedPrice, hc, hp]
  norm_num

/-! The general theorems on the actual mechanism. -/

example (S : Finset (Fin 5)) : (mechanism S).IsDSIC := mechanism_isDSIC S
example (S : Finset (Fin 5)) : (mechanism S).IsIndividuallyRational :=
  mechanism_isIndividuallyRational S
example : RandomizedMechanism.IsUniversallyTruthful (rsop (ι := Fin 5)) quasilinearUtility :=
  rsop_isUniversallyTruthful
example (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) : F2 b ≤ 4 * expectedRevenue b :=
  fourfold_of_card_le_two le_rfl b hb

-- Check the quantified proposition, not its truth.
example : FourfoldBound ↔
    ∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → F2 b ≤ 4 * expectedRevenue b :=
  Iff.rfl

/-! Pricing a bidder from its own side is not truthful: with one bidder, posting the
optimal price of the bidder's own sample charges its bid. -/

private noncomputable def ownSample :
    QuasilinearMechanism (Fin 1) (digitalGoodsAllocations (Fin 1)) where
  alloc b _ := (samplePrice univ b).elim 0 fun p => if p ≤ b 0 then 1 else 0
  pay b _ := (samplePrice univ b).elim 0 fun p => if p ≤ b 0 then p else 0
  alloc_mem b _ _ := by
    cases samplePrice univ b with
    | none => exact Or.inl rfl
    | some p =>
      by_cases h : p ≤ b 0
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])

example : ¬ ownSample.IsDSIC := by
  intro h
  have hu : (univ : Finset (Fin 1)) = {0} := by decide
  have h' := h 0 4 1 0 (by norm_num) (by norm_num) (fun _ => le_rfl)
  simp only [QuasilinearMechanism.utility, ownSample, hu, samplePrice_singleton,
    Function.update_self] at h'
  norm_num at h'

end MathlibExtTest.GameTheory.MechanismDesign.RandomSamplingOptimalPrice
