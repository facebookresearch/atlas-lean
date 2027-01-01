/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DirichletCanningsHaldane
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixation for two parental weight laws

With selection of order the inverse fourth root, constant weights give coefficient 2.
Equal probabilities on 1 and 3 give normalized second moment 5/4 and coefficient 8/5.
-/

namespace DomainsTest.Biology.PopulationGenetics.DirichletCanningsHaldane

open WantedExt.Biology.DirichletCanningsHaldaneWanted
open MeasureTheory Filter Asymptotics
open scoped ENNReal

private noncomputable def selection (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))

private lemma regime (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 8) ≤ selection n ∧
    selection n ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Real.rpow_le_rpow_of_exponent_le h (by norm_num),
    Real.rpow_le_rpow_of_exponent_le h (by norm_num)⟩

private lemma atPoint (f : ℝ → ℝ) (x : ℝ) : Integrable f (Measure.dirac x) :=
  integrable_dirac (by simp)

example : (fun n => fixationProb (Measure.dirac 3) n (selection n)) ~[atTop]
    fun n => 2 * selection n := by
  have h := fixationProb_isEquivalent_two_mul_div_rhoSq (Measure.dirac 3)
    (by simp) ⟨1, zero_lt_one, atPoint _ _⟩ (1 / 8) (by norm_num) (by norm_num)
    selection regime
  have hr : rhoSq (Measure.dirac 3) = 1 := by norm_num [rhoSq]
  simpa only [hr, div_one] using h

private noncomputable def weights : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac 3)

private instance instWeightsProbability : IsProbabilityMeasure weights where
  measure_univ := by
    simp [weights, ENNReal.inv_two_add_inv_two]

private lemma average (f : ℝ → ℝ) : (∫ y, f y ∂weights) = (f 1 + f 3) / 2 := by
  rw [weights, integral_smul_measure,
    integral_add_measure (atPoint f 1) (atPoint f 3),
    integral_dirac, integral_dirac]
  norm_num
  ring

example : (fun n => fixationProb weights n (selection n)) ~[atTop]
    fun n => 8 / 5 * selection n := by
  have hp : ∀ᵐ y ∂weights, 0 < y := by
    unfold weights
    apply Measure.ae_smul_measure
    simp
  have hi : Integrable (fun y => Real.exp (1 * y)) weights := by
    unfold weights
    apply Integrable.smul_measure _ (by simp)
    exact (atPoint _ 1).add_measure (atPoint _ 3)
  have h := fixationProb_isEquivalent_two_mul_div_rhoSq weights hp
    ⟨1, zero_lt_one, hi⟩ (1 / 8) (by norm_num) (by norm_num) selection regime
  have hr : rhoSq weights = 5 / 4 := by
    rw [rhoSq, average, average]
    norm_num
  rw [hr] at h
  convert h using 1
  ext n
  ring

end DomainsTest.Biology.PopulationGenetics.DirichletCanningsHaldane
