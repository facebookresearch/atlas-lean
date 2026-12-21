/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteBundleRevenue
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteBundleRevenue

open Finset Convexity MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.FairDivision.Indivisible (bundleValue)
open MathlibExt.GameTheory.MechanismDesign.FiniteBundleRevenue
open MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue (postedPayment postedRevenue)

private noncomputable def complements : BundleValuation Bool where
  value S := if S.card = 2 then 5 else if S.Nonempty then 1 else 0
  value_empty := by simp
  monotone := by
    intro S U h
    have hcard : S.card ≤ U.card := card_le_card h
    have hmax : U.card ≤ 2 := by simpa using card_le_univ U
    by_cases hs : S.card = 2
    · have hu : U.card = 2 := by omega
      simp [hs, hu]
    · by_cases hu : U.card = 2
      · simp only [hs, hu, ite_false, ite_true]
        split_ifs <;> norm_num
      · simp only [hs, hu, ite_false]
        by_cases he : S.Nonempty
        · simp [he, he.mono h]
        · simp only [he, ite_false]
          split_ifs <;> norm_num

private theorem subsets_bool (S : Finset Bool) : S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = univ := by
  revert S
  decide

private theorem buys_both : itemChoice (fun _ ↦ 2) complements = univ := by
  have h := itemChoice_utility (fun _ ↦ 2) complements univ
  rcases subsets_bool (itemChoice (fun _ ↦ 2) complements) with hS | hS | hS | hS
  all_goals
    first | exact hS | rw [hS] at h; norm_num [complements, itemPrice, Fintype.univ_bool] at h

-- All singleton surpluses are negative, but the unique maximizing subset buys both for 4.
example : (∀ g, complements.value {g} - itemPrice (fun _ ↦ 2) {g} < 0) ∧
    0 < complements.value (itemChoice (fun _ ↦ 2) complements) -
      itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2) complements) ∧
    itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2) complements) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g <;> norm_num [complements, itemPrice, Fintype.univ_bool]
  · rw [buys_both]
    norm_num [complements, itemPrice, Fintype.univ_bool]
  · rw [buys_both]
    norm_num [itemPrice, Fintype.univ_bool]

-- An additive type with the same singleton values chooses a different payment.
example :
    let v := BundleValuation.ofAdditive (fun _ : Bool ↦ 1) (fun _ ↦ zero_le_one)
    (∀ g, complements.value {g} = v.value {g}) ∧
      itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2) v) = 0 ∧
      itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2) complements) ≠
        itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2) v) := by
  dsimp only
  have hzero : itemPrice (fun _ ↦ 2) (itemChoice (fun _ ↦ 2)
      (BundleValuation.ofAdditive (fun _ : Bool ↦ 1) (fun _ ↦ zero_le_one))) = 0 := by
    rw [itemPrice_itemChoice_ofAdditive _ _ (fun _ ↦ zero_le_two)]
    norm_num [postedPayment]
  refine ⟨?_, hzero, ?_⟩
  · intro g
    cases g <;> norm_num [complements, Fintype.univ_bool]
  · rw [buys_both, hzero]
    norm_num [itemPrice, Fintype.univ_bool]

private noncomputable def tiePrices (g : Bool) : ℝ := if g then 3 else 0

private theorem tiePrices_nonneg (g : Bool) : 0 ≤ tiePrices g := by cases g <;> norm_num [tiePrices]

-- One positive-price equality tie, one free zero-value tie. Only payment is asserted.
example : itemPrice tiePrices
    (itemChoice tiePrices (BundleValuation.ofAdditive tiePrices tiePrices_nonneg)) = 3 := by
  rw [itemPrice_itemChoice_ofAdditive _ _ tiePrices_nonneg]
  norm_num [tiePrices, postedPayment, Fintype.univ_bool]

private noncomputable def prior : StdSimplex ℝ Unit := .single ()
private noncomputable def valuation (_ : Unit) : BundleValuation Bool := complements

private noncomputable def partialType (_ : Unit) : BundleValuation Bool :=
  BundleValuation.ofAdditive (fun g ↦ if g then 3 else 0) (by intro g; cases g <;> norm_num)

private theorem partialType_choice : itemChoice (fun _ ↦ 1) (partialType ()) = {true} := by
  have h := itemChoice_utility (fun _ ↦ 1) (partialType ()) {true}
  rcases subsets_bool (itemChoice (fun _ ↦ 1) (partialType ())) with hS | hS | hS | hS
  all_goals
    first
    | exact hS
    | rw [hS] at h
      norm_num [partialType, BundleValuation.ofAdditive, bundleValue,
        itemPrice, Fintype.univ_bool] at h

-- Item pricing returns the actual partial allocation, not just the right total payment.
example : itemMechanism partialType (fun _ ↦ 1) (fun _ ↦ ()) =
    (StdSimplex.single (fun g : Bool ↦ if g then some () else none), fun _ ↦ 1) := by
  simp [itemMechanism, partialType_choice, bundleLottery, itemPrice]

private noncomputable def zeroType (_ : Unit) : BundleValuation Bool :=
  BundleValuation.ofAdditive (fun _ ↦ 0) (fun _ ↦ le_rfl)

-- Selling for free at total indifference must allocate all goods, not the empty bundle.
example : bundleMechanism zeroType 0 (fun _ ↦ ()) =
    (StdSimplex.single (fun _ : Bool ↦ some ()), fun _ ↦ 0) := by
  simp [bundleMechanism, bundleLottery, postedPayment, zeroType, BundleValuation.ofAdditive,
    bundleValue]

-- Strictly positive surplus also trades; the no-sale branch never allocates or charges.
example : bundleMechanism valuation 4 (fun _ ↦ ()) =
    (StdSimplex.single (fun _ : Bool ↦ some ()), fun _ ↦ 4) := by
  norm_num [bundleMechanism, bundleLottery, postedPayment, valuation, complements]

example : bundleMechanism valuation 6 (fun _ ↦ ()) =
    (StdSimplex.single (fun _ : Bool ↦ none), fun _ ↦ 0) := by
  norm_num [bundleMechanism, bundleLottery, postedPayment, valuation, complements]

-- Equality at the grand-bundle price charges the price and is in unrestricted OPT's domain.
example : 5 ∈ feasibleRevenues valuation prior := by
  convert bundleRevenue_mem valuation prior 5 using 1
  norm_num [postedRevenue, FiniteMonopolyRevenue.tailMass, prior, valuation, complements,
    StdSimplex.single, Finsupp.single_apply]

-- The program models signed payments; nonnegative price restrictions belong to SREV/BREV.
example : -2 ∈ feasibleRevenues valuation prior := by
  convert bundleRevenue_mem valuation prior (-2) using 1
  norm_num [postedRevenue, FiniteMonopolyRevenue.tailMass, prior, valuation, complements,
    StdSimplex.single, Finsupp.single_apply]

example : 4 ∈ feasibleRevenues valuation prior := by
  convert itemRevenue_mem valuation prior (fun _ ↦ 2) using 1
  norm_num [FiniteMonopolyRevenue.expectedPayment, prior, valuation, buys_both, itemPrice,
    StdSimplex.single, Finsupp.single_apply, Fintype.univ_bool]

private theorem tight_item_price :
    itemPrice (fun _ ↦ 5 / 2) (itemChoice (fun _ ↦ 5 / 2) complements) = 5 := by
  let p : Bool → ℝ := fun _ ↦ 5 / 2
  let S := itemChoice p complements
  have hu := itemChoice_utility p complements univ
  have hu' : complements.value univ - itemPrice p univ = complements.value S - itemPrice p S := by
    apply le_antisymm hu
    change complements.value S - itemPrice p S ≤ _
    rcases subsets_bool S with he | he | he | he <;>
      rw [he] <;> norm_num [p, complements, itemPrice, Fintype.univ_bool]
  have hlo := itemChoice_payment p complements univ hu'
  have hhi : itemPrice p S ≤ itemPrice p univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by norm_num [p]
  convert le_antisymm hhi hlo using 1
  norm_num [p, itemPrice, Fintype.univ_bool]

-- The singleton prior on a complementary type gives exact, nonzero benchmarks.
example : srev valuation prior = 5 ∧ brev valuation prior = 5 ∧ opt valuation prior = 5 := by
  have hop : opt valuation prior ≤ 5 := by
    convert opt_le_expectedGrandValue valuation prior using 1
    norm_num [FiniteMonopolyRevenue.expectedPayment, prior, valuation, complements,
      StdSimplex.single, Finsupp.single_apply]
  have hitem : 5 ≤ srev valuation prior := by
    unfold srev
    refine le_csSup ⟨opt valuation prior, ?_⟩ ⟨fun _ ↦ 5 / 2, fun _ ↦ by norm_num, ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact le_csSup (feasibleRevenues_bddAbove valuation prior) (itemRevenue_mem valuation prior p)
    · norm_num [FiniteMonopolyRevenue.expectedPayment, prior, valuation, tight_item_price,
        StdSimplex.single, Finsupp.single_apply]
  have hbundle : 5 ≤ brev valuation prior := by
    unfold brev
    refine le_csSup ⟨opt valuation prior, ?_⟩ ⟨5, by norm_num, ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact le_csSup (feasibleRevenues_bddAbove valuation prior)
        (bundleRevenue_mem valuation prior p)
    · norm_num [postedRevenue, FiniteMonopolyRevenue.tailMass, prior, valuation, complements,
        StdSimplex.single, Finsupp.single_apply]
  have hs := srev_le_opt valuation prior
  have hb := brev_le_opt valuation prior
  exact ⟨le_antisymm (hs.trans hop) hitem, le_antisymm (hb.trans hop) hbundle,
    le_antisymm hop (hbundle.trans hb)⟩

end MathlibExtTest.GameTheory.MechanismDesign.FiniteBundleRevenue
