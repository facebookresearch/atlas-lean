/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SiteReliability
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Tests of exact pooling, empty populations and reliability bins. -/

namespace Cslib.MachineLearning.SiteReliability.Tests

-- The worked example: 2/20 and 8/20 events at a common forecast of 1/4. All rows
-- retain distinct indices even though many records have identical observed values.
private noncomputable def exampleTable : EncounterTable (Fin 40) Bool where
  encounters := Finset.univ
  site i := decide (20 ≤ i.val)
  forecast _ := 1 / 4
  outcome i := decide (i.val < 2 ∨ 20 ≤ i.val ∧ i.val < 28)
  forecast_mem _ _ := by constructor <;> norm_num

private theorem pop_false : population exampleTable (some false) {1/4} =
    Finset.univ.filter (fun i : Fin 40 => i.val < 20) := by
  classical
  ext i; simp [population, exampleTable]

private theorem pop_true : population exampleTable (some true) {1/4} =
    Finset.univ.filter (fun i : Fin 40 => 20 ≤ i.val) := by
  classical
  ext i; simp [population, exampleTable]

private theorem pop_all : population exampleTable none {1/4} = Finset.univ := by
  classical
  ext i; simp [population, exampleTable]

private theorem totals (g : Option Bool) (n k : ℕ) (hc : (population exampleTable g {1/4}).card = n)
    (hk : eventSum exampleTable (population exampleTable g {1/4}) = k) (hp : 0 < n) :
    (empirical_site_reliability exampleTable).profile g (1/4) = some ((k : ℝ) / n) := by
  apply ((empirical_site_reliability exampleTable).profile_value ..).mpr
  rw [hc, hk]; exact ⟨hp, rfl⟩

private theorem events_eq_card (I : Finset (Fin 40)) : eventSum exampleTable I =
    ((I.filter (fun i => i.val < 2 ∨ 20 ≤ i.val ∧ i.val < 28)).card : ℝ) := by
  classical
  simp [eventSum, exampleTable]

private theorem quarterRates : let R := empirical_site_reliability exampleTable
    R.profile (some false) (1/4) = some (2/20) ∧ R.profile (some true) (1/4) = some (8/20) ∧
    R.profile none (1/4) = some (1/4) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact totals _ 20 2 (by rw [pop_false]; decide +kernel)
      (by rw [pop_false, events_eq_card]; norm_cast) (by decide)
  · exact totals _ 20 8 (by rw [pop_true]; decide +kernel)
      (by rw [pop_true, events_eq_card]; norm_cast) (by decide)
  · convert totals none 40 10 (by rw [pop_all]; decide) (by
      rw [pop_all, events_eq_card]; norm_cast) (by decide) using 1
    norm_num

-- In the 40-row example the count-weighted term hidden by pooling is exactly 9/10.
example : let R := empirical_site_reliability exampleTable
    (∑ g ∈ attainedSites exampleTable, ((population exampleTable (some g) {1/4}).card : ℝ) *
      ((R.profile (some g) (1/4)).getD (1/4) - 1/4)^2) = 9/10 := by
  dsimp only
  have sites : attainedSites exampleTable = Finset.univ := by
    let : DecidableEq Bool := Classical.decEq Bool
    apply Finset.eq_univ_of_forall; intro g; cases g
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨20, Finset.mem_univ _, rfl⟩
  have c₀ : (population exampleTable (some false) {1/4}).card = 20 := by rw [pop_false]; decide
  have c₁ : (population exampleTable (some true) {1/4}).card = 20 := by rw [pop_true]; decide
  rw [sites, Fintype.sum_bool, quarterRates.1, quarterRates.2.1, c₀, c₁]; norm_num

-- Pooled error is zero at 1/4, but the between-site term is nonzero. Thus exact
-- calibration of the pool does not imply that the two contributing sites agree.
example : let R := empirical_site_reliability exampleTable
    (∑ g ∈ attainedSites exampleTable, ((population exampleTable (some g) {1/4}).card : ℝ) *
      ((R.profile (some g) (1/4)).getD (1/4) - 1/4)^2) ≠ 0 := by
  dsimp only
  intro h
  have g : false ∈ attainedSites exampleTable := by
    let : DecidableEq Bool := Classical.decEq Bool
    rw [attainedSites, Finset.mem_image]; exact ⟨0, Finset.mem_univ _, rfl⟩
  have agree := ((pooled_squared_error _ quarterRates.2.2).2.mp h) false g
    (by rw [pop_false]; decide)
  rw [quarterRates.1] at agree
  norm_num at agree

-- Unequal site sizes: one event in a singleton site, no events in the other three rows.
-- Pooling gives 1/4, not the unweighted average of the site rates (1/2).
private def unequal : EncounterTable (Fin 4) ℕ where
  encounters := Finset.univ
  site i := if i = 0 then 7 else 8
  forecast _ := 1
  outcome i := decide (i = 0)
  forecast_mem _ _ := by simp

example : let R := empirical_site_reliability unequal
    R.profile none 1 = some (1 / 4) ∧ R.profile (some 8) 1 = some 0 ∧
      R.profile (some 99) 1 = none := by
  dsimp only
  let R := empirical_site_reliability unequal
  have pool : population unequal none {1} = Finset.univ := by ext; simp [population, unequal]
  have eight : population unequal (some 8) {1} = Finset.univ.erase 0 := by
    ext i; by_cases h : i = 0 <;> simp [population, unequal, h]
  have missing : population unequal (some 99) {1} = ∅ := by
    ext i; by_cases h : i = 0 <;> simp [population, unequal, h]
  refine ⟨(R.profile_value ..).mpr ?_, (R.profile_value ..).mpr ?_, (R.profile_none ..).mpr ?_⟩
  · rw [pool]; norm_num [eventSum, unequal]
  · rw [eight]; norm_num [eventSum, unequal]
  · rw [missing]; rfl

-- A bin can lie on the diagonal even when both individual forecasts in it are wrong.
-- In this table the forecast 0 has outcome 1 and forecast 1 has outcome 0.
private def reversed : EncounterTable Bool Unit where
  encounters := Finset.univ
  site _ := ()
  forecast i := if i then 1 else 0
  outcome i := !i
  forecast_mem i _ := by cases i <;> simp

example : let R := empirical_site_reliability reversed
    R.binCalibrated none Set.univ ∧ ¬ R.calibrated none ∧ R.profile none (1/2) = none := by
  dsimp only
  let R := empirical_site_reliability reversed
  have pop : population reversed none Set.univ = Finset.univ := by ext; simp [population, reversed]
  have zero : population reversed none {0} = {false} := by
    ext i; cases i <;> simp [population, reversed]
  have empty : population reversed none {(1/2 : ℝ)} = ∅ := by
    ext i; cases i <;> norm_num [population, reversed]
  refine ⟨(R.bin_calibration ..).mpr ⟨1/2, (R.bin_value ..).mpr ?_⟩, ?_, (R.profile_none ..).mpr ?_⟩
  · rw [pop]; norm_num [eventSum, reversed, Fintype.sum_bool]
  · intro cal
    have h := (R.calibration none).mp cal 0 (by simp [zero])
    have eq := ((R.profile_value ..).mp h).2
    rw [zero] at eq
    norm_num [eventSum, reversed] at eq
  · rw [empty]; rfl

end Cslib.MachineLearning.SiteReliability.Tests
