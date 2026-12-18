/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.ScoreBinMixture
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for event probability within a score bin as a mixture over sites

A uniform law on four outcomes with three sites and a binary score tests a
three-point score bin containing two positive-mass joint cells with different
within-bin weights and event rates, while the third site has no mass in the bin
and is excluded from the index. The test applies
`MathlibExt.ComputerScience.ScoreBinMixture.event_probability_eq_sum_site_weight_mul_rate`
to derive the conditional event probability `2 / 3` as `2 / 3 * (1 / 2) + (1 / 3) * 1`.

Source: H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes*
(2014), §1.4.2, “Law of Total Probability”, applied under the conditional law of the score bin.
https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php

Source: J. Vaicenavicius et al., *Evaluating model calibration in classification*
(2019), §3.1, equation (4), for the conditional-label interpretation of calibration.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.ComputerScience.ScoreBinMixture

private instance testInst :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) where
  measure_univ := by
    rw [Measure.uniformOfFinset_apply]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

private def testS : Fin 4 → ℝ := fun i => if i = 3 then 1 else 0

private def testG : Fin 4 → Fin 3 := fun i => ⟨i.val / 2, by have hi := i.isLt; omega⟩

private def testY : Fin 4 → Bool := fun i => decide (i.val = 0 ∨ i.val = 2)

example : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real
    {i | testY i = true} = 2 / 3 := by
  have hY : MeasurableSet {ω : Fin 4 | testY ω = true} := (Set.toFinite _).measurableSet
  have hG : ∀ g : Fin 3, MeasurableSet {ω : Fin 4 | testG ω = g} :=
    fun _ => (Set.toFinite _).measurableSet
  have hS : Measurable testS := Measurable.of_discrete
  have hGfinite : (Set.range testG).Finite := Set.finite_range testG
  have hSfinite : (Set.range testS).Finite := Set.finite_range testS
  have hSbounds : ∀ ω : Fin 4, testS ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    unfold testS
    by_cases hi : i = 3 <;> simp [hi]
  have hBin : {i : Fin 4 | testS i = 0} = {0, 1, 2} := by
    ext i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    unfold testS
    fin_cases i <;> simp
  have hJ0 : {i : Fin 4 | testG i = 0 ∧ testS i = 0} = {0, 1} := by
    ext i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    unfold testS testG
    fin_cases i <;> simp
  have hJ1 : {i : Fin 4 | testG i = 1 ∧ testS i = 0} = {2} := by
    ext i
    simp only [Set.mem_singleton_iff]
    unfold testS testG
    fin_cases i <;> simp
  have hJ2 : {i : Fin 4 | testG i = 2 ∧ testS i = 0} = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false]
    unfold testS testG
    fin_cases i <;> simp
  have hQ0 : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({0} : Set (Fin 4)) = 4⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ 0)]
    rfl
  have hQ1 : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({1} : Set (Fin 4)) = 4⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ 1)]
    rfl
  have hQ2 : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({2} : Set (Fin 4)) = 4⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ 2)]
    rfl
  have hmemB0 : (0 : Fin 4) ∈ {i | testS i = 0} := by
    simp only [testS]
    simp
  have hpos0 : 0 < (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({0} : Set (Fin 4)) := by
    rw [hQ0]
    norm_num
  have hs : 0 < (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testS i = 0} :=
    lt_of_lt_of_le hpos0 (measure_mono (Set.singleton_subset_iff.mpr hmemB0))
  have hI : ∀ g : Fin 3, g ∈ ({0, 1} : Finset (Fin 3)) ↔
      0 < (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testG i = g ∧ testS i = 0} := by
    intro g
    fin_cases g
    · simp
      have hmem : (0 : Fin 4) ∈ {i | testG i = 0 ∧ testS i = 0} := by
        simp only [testG, testS]
        constructor
        · decide
        · simp
      exact lt_of_lt_of_le hpos0 (measure_mono (Set.singleton_subset_iff.mpr hmem))
    · simp
      have hmem : (2 : Fin 4) ∈ {i | testG i = 1 ∧ testS i = 0} := by
        simp only [testG, testS]
        constructor
        · decide
        · simp
      have hpos2 : 0 < (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({2} : Set (Fin 4)) := by
        rw [hQ2]
        norm_num
      exact lt_of_lt_of_le hpos2 (measure_mono (Set.singleton_subset_iff.mpr hmem))
    · simp
      rw [hJ2]
      simp
  have hQB : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testS i = 0} = 3 / 4 := by
    rw [hBin]
    rw [Measure.uniformOfFinset_apply]
    norm_num
    rfl
  have hQBreal : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testS i = 0}).toReal = 3 / 4 := by
    rw [hQB]
    norm_num
  have hEA0 : ({i : Fin 4 | testY i = true} ∩ {i : Fin 4 | testG i = 0 ∧ testS i = 0}) = {0} := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    unfold testY testG testS
    fin_cases i <;> simp
  have hEA1 : ({i : Fin 4 | testY i = true} ∩ {i : Fin 4 | testG i = 1 ∧ testS i = 0}) = {2} := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    unfold testY testG testS
    fin_cases i <;> simp
  have hA0real : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testG i = 0 ∧ testS i = 0}).toReal = 1 / 2 := by
    rw [hJ0]
    have hU : (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) ({0, 1} : Set (Fin 4))
        = (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {0} +
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {1} := by
      have hEq : ({0, 1} : Set (Fin 4)) = {0} ∪ {1} := rfl
      have hDisj : Disjoint ({0} : Set (Fin 4)) {1} := by
        rw [Set.disjoint_left]
        rintro x rfl h
        simp at h
      rw [hEq, measure_union hDisj (measurableSet_singleton 0)]
    rw [hU, hQ0, hQ1]
    have ht : ((4⁻¹ : ENNReal)).toReal = (1 / 4 : ℝ) := by norm_num
    have hf : ((4⁻¹ : ENNReal)) ≠ ⊤ := by norm_num
    rw [ENNReal.toReal_add hf hf, ht]
    norm_num
  have hA1real : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) {i | testG i = 1 ∧ testS i = 0}).toReal = 1 / 4 := by
    rw [hJ1, hQ2]
    norm_num
  have hEA0real : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))
      ({i : Fin 4 | testY i = true} ∩ {i : Fin 4 | testG i = 0 ∧ testS i = 0})).toReal = 1 / 4 := by
    rw [hEA0, hQ0]
    norm_num
  have hEA1real : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))
      ({i : Fin 4 | testY i = true} ∩ {i : Fin 4 | testG i = 1 ∧ testS i = 0})).toReal = 1 / 4 := by
    rw [hEA1, hQ2]
    norm_num
  have hBmeas : MeasurableSet {i : Fin 4 | testS i = 0} := hS (measurableSet_singleton 0)
  have hA0meas : MeasurableSet {i : Fin 4 | testG i = 0 ∧ testS i = 0} := (hG 0).inter hBmeas
  have hA1meas : MeasurableSet {i : Fin 4 | testG i = 1 ∧ testS i = 0} := (hG 1).inter hBmeas
  have hw0 : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real
      {i | testG i = 0} = 2 / 3 := by
    have hEq : ({i : Fin 4 | testS i = 0} ∩ {i : Fin 4 | testG i = 0}) =
        {i : Fin 4 | testG i = 0 ∧ testS i = 0} := by
      ext i
      simp [Set.mem_inter_iff, And.comm]
    rw [Measure.real_def, cond_apply hBmeas, hEq, ENNReal.toReal_mul, ENNReal.toReal_inv, hQBreal, hA0real]
    norm_num
  have hw1 : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real
      {i | testG i = 1} = 1 / 3 := by
    have hEq : ({i : Fin 4 | testS i = 0} ∩ {i : Fin 4 | testG i = 1}) =
        {i : Fin 4 | testG i = 1 ∧ testS i = 0} := by
      ext i
      simp [Set.mem_inter_iff, And.comm]
    rw [Measure.real_def, cond_apply hBmeas, hEq, ENNReal.toReal_mul, ENNReal.toReal_inv, hQBreal, hA1real]
    norm_num
  have hr0 : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testG i = 0 ∧ testS i = 0}]).real
      {i | testY i = true} = 1 / 2 := by
    rw [Measure.real_def, cond_apply hA0meas, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, hA0real, hEA0real]
    norm_num
  have hr1 : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testG i = 1 ∧ testS i = 0}]).real
      {i | testY i = true} = 1 := by
    rw [Measure.real_def, cond_apply hA1meas, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, hA1real, hEA1real]
    norm_num
  have hmain := MathlibExt.ComputerScience.ScoreBinMixture.event_probability_eq_sum_site_weight_mul_rate
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) testY testG testS hY hG hS hGfinite hSfinite hSbounds 0 hs ({0, 1} : Finset (Fin 3)) hI
  simp only at hmain
  rw [hmain]
  have hcoe : (∑ g : ↥(({0, 1} : Finset (Fin 3))),
        ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real {i | testG i = (g : Fin 3)} *
          ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testG i = (g : Fin 3) ∧ testS i = 0}]).real {i | testY i = true})
      = ∑ g ∈ ({0, 1} : Finset (Fin 3)),
        ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real {i | testG i = g} *
          ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testG i = g ∧ testS i = 0}]).real {i | testY i = true} :=
    Finset.sum_coe_sort ({0, 1} : Finset (Fin 3)) (fun g =>
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testS i = 0}]).real {i | testG i = g} *
        ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)))[|{i | testG i = g ∧ testS i = 0}]).real {i | testY i = true})
  rw [hcoe, Finset.sum_insert (by decide), Finset.sum_singleton, hw0, hr0, hw1, hr1]
  norm_num

end MathlibExtTest.ComputerScience.ScoreBinMixture
