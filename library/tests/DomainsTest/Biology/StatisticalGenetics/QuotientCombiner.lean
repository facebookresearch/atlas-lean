/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.QuotientCombiner
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the quotient combiner of an independent p-value and e-value

Value checks for `quotientCombiner` (unclipped and clipped), validity of the combiner on a
non-degenerate two-point independent pair with tight e-value budget, exact tightness of the
resulting bound, and uniqueness of the combiner among validity-preserving monotone
competitors below it.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.QuotientCombiner

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open WantedExt.Biology.QuotientCombinerWanted
open scoped ENNReal

/-- Two-point test law: Bernoulli with mass `1 / 2` on each point. -/
private noncomputable def testMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨(1/2 : ℝ), by norm_num, by norm_num⟩

/-- The test law is a probability measure. -/
private instance testMeasure_isProbability : IsProbabilityMeasure testMeasure := by
  simp only [testMeasure]
  infer_instance

/-- Mass `1 / 2` at `true` under the test law. -/
private theorem test_singleton_true :
    testMeasure {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
  simp only [testMeasure]
  classical
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (show (true : Bool) ∈ ({true} : Set Bool) from by simp)
    (show (false : Bool) ∉ ({true} : Set Bool) from by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal (x := 1 / 2) (by norm_num)).symm

/-- Mass `1 / 2` at `false` under the test law. -/
private theorem test_singleton_false :
    testMeasure {false} = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hmain : testMeasure {false} = ENNReal.ofReal (1 - 1 / 2 : ℝ) := by
    simp only [testMeasure]
    classical
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (show (true : Bool) ∉ ({false} : Set Bool) from by simp)
      (show (false : Bool) ∈ ({false} : Set Bool) from by simp)]
    exact (ENNReal.ofReal_eq_coe_nnreal (x := 1 - 1 / 2) (by norm_num)).symm
  rw [hmain]
  congr 1
  norm_num

/-- Two-point p-value: `1 / 2` on `false`, `1` on `true`. -/
private noncomputable def testP : Bool → unitInterval :=
  fun b => if b then ⟨1, zero_le_one, le_rfl⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

/-- Two-point e-value: `2` on `false`, `0` on `true`. -/
private noncomputable def testY : Bool → ℝ≥0∞ :=
  fun b => if b then 0 else ENNReal.ofReal 2

/-- Values of the test p-value and e-value. -/
private theorem testP_false : testP false = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  simp [testP]

/-- Values of the test p-value and e-value. -/
private theorem testY_false : testY false = ENNReal.ofReal 2 := by simp [testY]

/-- Values of the test p-value and e-value. -/
private theorem testY_true : testY true = 0 := by simp [testY]

/-- The combiner at `(1 / 2, 2)`: unclipped quotient `1 / 4`. -/
private theorem quotientCombiner_half_two :
    ((quotientCombiner (testP false) (testY false) : unitInterval) : ℝ) = 1 / 4 := by
  rw [testP_false, testY_false]
  have hdiv : ENNReal.ofReal ((1 : ℝ) / 2) / ENNReal.ofReal 2 = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    norm_num
  have hcalc : (min (ENNReal.ofReal ((1 : ℝ) / 2) / ENNReal.ofReal 2) 1).toReal = 1 / 4 := by
    rw [hdiv, min_eq_left (by
      calc ENNReal.ofReal ((1 : ℝ) / 4) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (by norm_num)
        _ = 1 := ENNReal.ofReal_one), ENNReal.toReal_ofReal (by norm_num)]
  exact hcalc

/-- The combiner at `(1, 1 / 2)`: the quotient clips at `1`. -/
private theorem quotientCombiner_one_half :
    ((quotientCombiner ⟨1, zero_le_one, le_rfl⟩ (ENNReal.ofReal (1 / 2)) : unitInterval) : ℝ) =
      1 := by
  have hdiv : ENNReal.ofReal (1 : ℝ) / ENNReal.ofReal (1 / 2) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    norm_num
  have hcalc : (min (ENNReal.ofReal (1 : ℝ) / ENNReal.ofReal (1 / 2)) 1).toReal = 1 := by
    rw [hdiv, min_eq_right (by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by norm_num)),
      ENNReal.toReal_one]
  exact hcalc

/-- The test p-value is valid on the product with the test e-value law. -/
private theorem testP_valid :
    IsValidPValue (testMeasure.prod testMeasure)
      (fun ω : Bool × Bool => ((testP ω.1 : unitInterval) : ℝ)) := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hset : {ω : Bool × Bool | (((testP ω.1 : unitInterval)) : ℝ) ≤ t} =
      {b : Bool | (((testP b : unitInterval)) : ℝ) ≤ t} ×ˢ Set.univ := by
    ext ω
    simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one]
  by_cases ht1' : t = 1
  · subst ht1'
    rw [ENNReal.ofReal_one]
    exact prob_le_one
  · by_cases htp : (1 : ℝ) / 2 ≤ t
    · have hset2 : {b : Bool | (((testP b : unitInterval)) : ℝ) ≤ t} = {false} := by
        ext b
        cases b
        · simpa [testP] using htp
        · have hne : ¬ (1 : ℝ) ≤ t := by
            intro h
            apply ht1'
            linarith
          simpa [testP] using hne
      rw [hset2, test_singleton_false]
      exact ENNReal.ofReal_le_ofReal htp
    · have hset2 : {b : Bool | (((testP b : unitInterval)) : ℝ) ≤ t} = ∅ := by
        ext b
        cases b
        · simpa [testP] using htp
        · have hne : ¬ (1 : ℝ) ≤ t := by
            intro h
            apply ht1'
            linarith
          simpa [testP] using hne
      rw [hset2, measure_empty]
      exact zero_le

/-- The test e-value has expectation exactly one. -/
private theorem testY_integral :
    ∫⁻ ω, testY ω.2 ∂(testMeasure.prod testMeasure) = 1 := by
  have hinner : ∫⁻ j, testY j ∂testMeasure =
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 := by
    rw [lintegral_fintype, Fintype.sum_bool, test_singleton_true,
      test_singleton_false]
    simp only [testY]
    simp
    ring
  have hprod : ∫⁻ ω, testY ω.2 ∂(testMeasure.prod testMeasure) =
      ∫⁻ _x, (∫⁻ j, testY j ∂testMeasure) ∂testMeasure :=
    lintegral_prod _ ((measurable_of_countable _).aemeasurable)
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hprod, hinner, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_mul (by norm_num), h12, ENNReal.ofReal_one]

/-- Validity of the combiner on the two-point test instance. -/
private theorem test_validity :
    IsValidPValue (testMeasure.prod testMeasure)
      (fun ω : Bool × Bool =>
        ((quotientCombiner (testP ω.1) (testY ω.2) : unitInterval) : ℝ)) := by
  exact (quotientCombiner_valid_and_admissible.{0, 0}).1 (Bool × Bool)
    (testMeasure.prod testMeasure)
    (fun ω => testP ω.1) (fun ω => testY ω.2)
    (measurable_of_countable _) (measurable_of_countable _)
    testP_valid testY_integral.le
    (indepFun_prod (measurable_of_countable _) (measurable_of_countable _))

/-- Tightness: the combiner hits level `1 / 4` with probability exactly `1 / 4`. -/
private theorem test_tight :
    (testMeasure.prod testMeasure)
        {ω : Bool × Bool |
          ((quotientCombiner (testP ω.1) (testY ω.2) : unitInterval) : ℝ) ≤ 1 / 4} =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  apply le_antisymm
  · exact test_validity _ ⟨by norm_num, by norm_num⟩
  · have hsub : {(false, false)} ⊆
        {ω : Bool × Bool |
          ((quotientCombiner (testP ω.1) (testY ω.2) : unitInterval) : ℝ) ≤ 1 / 4} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      exact quotientCombiner_half_two.le
    have hsing : ({(false, false)} : Set (Bool × Bool)) = {false} ×ˢ {false} := by
      ext ω
      obtain ⟨a, b⟩ := ω
      simp
    have h44 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    have hpt : (testMeasure.prod testMeasure) ({(false, false)} : Set (Bool × Bool)) =
        ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [hsing, Measure.prod_prod, test_singleton_false,
        ← ENNReal.ofReal_mul (by norm_num), h44]
    rw [← hpt]
    exact measure_mono hsub

/-- Uniqueness: a validity-preserving monotone competitor below the combiner equals it. -/
private theorem quotientCombiner_unique_minimal
    (F : unitInterval → ℝ≥0∞ → unitInterval)
    (hFp : ∀ e, Monotone (fun p => F p e))
    (hFe : ∀ p, Antitone (F p))
    (hFvalid : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (_hPm : Measurable P) (_hEm : Measurable E)
      (_hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (_hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (_hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
    (hFle : ∀ p e, F p e ≤ quotientCombiner p e)
    (p : unitInterval) (e : ℝ≥0∞) :
    F p e = quotientCombiner p e := by
  have hno := (quotientCombiner_valid_and_admissible.{0, 0}).2 F hFp hFe hFvalid hFle
  apply le_antisymm (hFle p e)
  by_contra hcon
  exact hno ⟨p, e, lt_of_not_ge hcon⟩

end DomainsTest.Biology.QuotientCombiner
