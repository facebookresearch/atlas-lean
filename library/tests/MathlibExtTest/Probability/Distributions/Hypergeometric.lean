/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric

@[expose] public section

open Finset ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.Hypergeometric

/-- Two draws from an urn of `5` items with `2` marked: `P(k = 1) = C(2,1) C(3,1) / C(5,2)`. -/
example : hypergeometricReal 5 2 2 1 = 3 / 5 := by
  norm_num [hypergeometricReal, Nat.choose]

/-- Both marked items drawn: `P(k = 2) = 1 / 10`. -/
example : hypergeometricReal 5 2 2 2 = 1 / 10 := by
  norm_num [hypergeometricReal, Nat.choose]

/-- Boundary: more successes than draws, or than marked items, has probability `0`. -/
example : hypergeometricReal 5 2 2 3 = 0 := hypergeometricReal_of_lt (by norm_num)

example : hypergeometricReal 10 1 5 2 = 0 := hypergeometricReal_of_lt' (by norm_num)

/-- Boundary: drawing the whole urn gives `K` marked items surely. -/
example : hypergeometricReal 4 3 4 3 = 1 := by
  norm_num [hypergeometricReal]

/-- Boundary: no draws gives `k = 0` surely. -/
example : hypergeometricReal 7 3 0 0 = 1 := by
  norm_num [hypergeometricReal]

/-- Junk value outside the domain `n ≤ N`: with `3` draws from `2` items `C(2, 3) = 0`, so the
mass function is `0` (it is not a probability there). -/
example : hypergeometricReal 2 1 3 1 = 0 := by
  norm_num [hypergeometricReal]

/-- Normalization and mean for `N = 5`, `K = 2`, `n = 2`: mean `n K / N = 4 / 5`. -/
example : ∑ k ∈ range 3, hypergeometricReal 5 2 2 k = 1 :=
  sum_hypergeometricReal (by norm_num) (by norm_num)

example : ∑ k ∈ range 3, (k : ℝ) * hypergeometricReal 5 2 2 k = 2 * 2 / 5 := by
  exact_mod_cast sum_mul_hypergeometricReal (N := 5) (K := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num)

/-- Direct evaluation of the mean agrees with `sum_mul_hypergeometricReal`. -/
example : ∑ k ∈ range 3, (k : ℝ) * hypergeometricReal 5 2 2 k = 4 / 5 := by
  norm_num [Finset.sum_range_succ, hypergeometricReal, Nat.choose]

/-- Second factorial moment for `N = 5`, `K = 2`, `n = 2`: `2·1·2·1 / (5·4) = 1/5`, by the
theorem and by direct evaluation (only `k = 2` contributes: `2 · 1 · 1/10`). -/
example : ∑ k ∈ range 3, (k : ℝ) * ((k : ℝ) - 1) * hypergeometricReal 5 2 2 k = 1 / 5 := by
  rw [sum_mul_sub_one_mul_hypergeometricReal (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ∑ k ∈ range 3, (k : ℝ) * ((k : ℝ) - 1) * hypergeometricReal 5 2 2 k = 1 / 5 := by
  norm_num [Finset.sum_range_succ, hypergeometricReal, Nat.choose]

/-- Variance for `N = 5`, `K = 2`, `n = 2`: `2·2·3·3 / (5²·4) = 9/25`, by the theorem and by
direct evaluation around the mean `4/5`. -/
example : ∑ k ∈ range 3, ((k : ℝ) - 2 * 2 / 5) ^ 2 * hypergeometricReal 5 2 2 k = 9 / 25 := by
  have h := sum_sq_sub_mean_mul_hypergeometricReal (N := 5) (K := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

example : ∑ k ∈ range 3, ((k : ℝ) - 4 / 5) ^ 2 * hypergeometricReal 5 2 2 k = 9 / 25 := by
  norm_num [Finset.sum_range_succ, hypergeometricReal, Nat.choose]

/-- Boundary `n = N`: drawing the whole urn is deterministic, variance `0`. -/
example : ∑ k ∈ range 5, ((k : ℝ) - 4 * 3 / 4) ^ 2 * hypergeometricReal 4 3 4 k = 0 := by
  have h := sum_sq_sub_mean_mul_hypergeometricReal (N := 4) (K := 3) (n := 4) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

#print axioms sum_mul_sub_one_mul_hypergeometricReal
#print axioms sum_sq_sub_mean_mul_hypergeometricReal

/-- The `PMF` assigns the hypergeometric mass. -/
example : hypergeometric 5 2 2 (by norm_num) (by norm_num) 1 = ENNReal.ofReal (3 / 5) := by
  rw [hypergeometric_apply]
  norm_num [hypergeometricReal, Nat.choose]

/-- Mixed moment for `N = 4`, `K = 2`, `n = 2`: `E[X (2 - X)] = 2 · 1 · 2 · 2 / (4 · 3) = 2/3`. -/
example : ∑ k ∈ range (2 + 1), (k : ℝ) * ((2 : ℕ) - k) * hypergeometricReal 4 2 2 k = 2 / 3 := by
  rw [sum_mul_sub_mul_hypergeometricReal (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- The same by direct computation: `X = 1` has probability `4/6`. -/
example : ∑ k ∈ range (2 + 1), (k : ℝ) * ((2 : ℕ) - k) * hypergeometricReal 4 2 2 k = 2 / 3 := by
  norm_num [Finset.sum_range_succ, hypergeometricReal, Nat.choose]

/-- Summed over the number of marked items, drawing `1` marked item in `2` draws from `4` items
has total weight `5/3`. -/
example : ∑ K ∈ range (4 + 1), hypergeometricReal 4 K 2 1 = 5 / 3 := by
  rw [sum_hypergeometricReal_marked (by norm_num) (by norm_num)]; norm_num

open MeasureTheory

/-- With no population and no draws the sample is empty and the marked count has law
`hypergeometric 0 0 0`. -/
example : HasLaw (fun s : Finset (Fin 0) ↦ (s ∩ ∅).card)
    (hypergeometric 0 0 0 le_rfl le_rfl).toMeasure
    (Measure.uniformOfFinset (univ.powersetCard 0)) := by
  simpa only [Fintype.card_fin, card_empty, id_eq] using
    HasLaw.card_inter_hypergeometric (n := 0) HasLaw.id (∅ : Finset (Fin 0)) (by simp)

/-- Under any uniform two-item sampling design on five items with two marks, exactly one
mark appears with probability `3/5`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Finset (Fin 5)}
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard 2)) P)
    (M : Finset (Fin 5)) (hM : M.card = 2) :
    P.real {ω | (S ω ∩ M).card = 1} = 3 / 5 := by
  have h := hS.card_inter_hypergeometric M (by simp)
  rw [h.measureReal_eq (p := fun k ↦ k = 1) (measurableSet_singleton 1),
    Set.ofPred_eq_eq_singleton, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hypergeometric_apply,
    ENNReal.toReal_ofReal (hypergeometricReal_nonneg _ _ _ _)]
  norm_num [hypergeometricReal, hM, Nat.choose]

/-- With three of five items marked, a sample of size four cannot contain just one mark. -/
example (M : Finset (Fin 5)) (hM : M.card = 3) :
    (Measure.uniformOfFinset (univ.powersetCard 4)).map (fun s ↦ (s ∩ M).card) {1} = 0 := by
  have h := HasLaw.card_inter_hypergeometric (n := 4) HasLaw.id M (by simp)
  simp only [id_eq] at h
  rw [h.map_eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hypergeometric_apply]
  norm_num [hypergeometricReal, hM, Nat.choose]

#print axioms HasLaw.card_inter_hypergeometric

end MathlibExtTest.Probability.Distributions.Hypergeometric
