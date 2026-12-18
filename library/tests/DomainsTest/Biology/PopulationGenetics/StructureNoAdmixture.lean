/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.StructureNoAdmixture
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for STRUCTURE without admixture

Concrete allele counts, positive-evidence label probabilities, the zero-evidence extension,
and the full conditionals and stationary sweep for a two-population model.
-/

namespace DomainsTest.Biology.StructureNoAdmixture

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StructureNoAdmixtureWanted
open scoped ENNReal

private def data : Observations 2 2 (fun _ => 1) := fun t =>
  if t.1 = 0 then (if t.2 = 0 then (0, 0) else (0, 1))
  else if t.2 = 0 then (1, 1) else (1, 0)

private def labels : Labels 2 1 := id

private noncomputable def frequencies : Frequencies 1 2 (fun _ => 1) := fun t j =>
  if t.1 = 0 then (if j = 0 then 3 / 4 else 1 / 4)
  else if j = 0 then 1 / 4 else 3 / 4

private def concentrations : (l : Fin 2) → Fin (1 + 1) → ℝ := fun _ _ => 1

private theorem simplex_frequencies : IsSimplex frequencies := by
  constructor
  · intro t j
    unfold frequencies
    split_ifs <;> norm_num
  · intro t
    change (∑ j : Fin 2, frequencies t j) = 1
    rw [Fin.sum_univ_two]
    by_cases ht : t.1 = 0 <;> norm_num [frequencies, ht]

example : (observationLaw labels frequencies simplex_frequencies) {y | (y (0, 0)).1 = 0} =
    ENNReal.ofReal (3 / 4 : ℝ) ∧
    (observationLaw labels frequencies simplex_frequencies) {y | (y (0, 1)).2 = 1} =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  have h := (structure_no_admixture_gibbs 2 1 2 (fun _ => 1) concentrations
    (by intro l j; norm_num [concentrations]) data).1 labels frequencies simplex_frequencies
  constructor
  · simpa [labels, frequencies] using h.2 0 0 0 0
  · simpa [labels, frequencies] using h.2 0 1 1 1

example : alleleCount data labels 0 0 0 = 2 := by
  simp [alleleCount, data, labels, Finset.filter_insert, Finset.filter_singleton,
    show (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide]

example : alleleCount data labels 0 1 0 = 1 ∧ alleleCount data labels 0 1 1 = 1 := by
  simp [alleleCount, data, labels, Finset.filter_insert, Finset.filter_singleton,
    show (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide]

example : alleleCount data labels 1 0 1 = 2 ∧ alleleCount data labels 1 0 0 = 0 := by
  simp [alleleCount, data, labels, Finset.filter_insert, Finset.filter_singleton,
    show (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide]

example : alleleCount (K := 1) data (fun _ => 0) 1 0 0 = 0 ∧
    alleleCount (K := 1) data (fun _ => 0) 1 0 1 = 0 := by
  simp [alleleCount]

example : frequencyDraw concentrations data labels =
    Measure.pi (fun t : Fin 2 × Fin 2 => dirichletMeasure
      (fun j : Fin 2 => if t.2 = 0 then
        (if t.1 = 0 then (if j = 0 then 3 else 1) else if j = 0 then 1 else 3)
        else 2)) := by
  unfold frequencyDraw
  congr 1
  funext t
  congr 1
  funext j
  rcases t with ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> fin_cases j <;>
    norm_num [concentrations, alleleCount, data, labels, Finset.filter_insert,
      Finset.filter_singleton,
      show (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide]

example : labelWeight data frequencies 0 0 = ENNReal.ofReal (27 / 256 : ℝ) ∧
    labelWeight data frequencies 0 1 = ENNReal.ofReal (3 / 256 : ℝ) := by
  norm_num [labelWeight, data, frequencies, Fin.prod_univ_two, ← ENNReal.ofReal_mul]

example : (labelDraw data frequencies) {z | z 0 = 0} = ENNReal.ofReal (9 / 10 : ℝ) := by
  have h := structure_no_admixture_gibbs 2 1 2 (fun _ => 1) concentrations
    (by intro l j; norm_num [concentrations]) data
  have h0 : labelWeight data frequencies 0 0 = ENNReal.ofReal (27 / 256 : ℝ) := by
    norm_num [labelWeight, data, frequencies, Fin.prod_univ_two, ← ENNReal.ofReal_mul]
  have h1 : labelWeight data frequencies 0 1 = ENNReal.ofReal (3 / 256 : ℝ) := by
    norm_num [labelWeight, data, frequencies, Fin.prod_univ_two, ← ENNReal.ofReal_mul]
  have hs : (∑ k, labelWeight data frequencies 0 k) = ENNReal.ofReal (30 / 256 : ℝ) := by
    change (∑ k : Fin 2, labelWeight data frequencies 0 k) = ENNReal.ofReal (30 / 256 : ℝ)
    rw [Fin.sum_univ_two, h0, h1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hm := h.2.2.2.2.2.2.2.2.2.2.1 frequencies 0 (by rw [hs]; norm_num) 0
  rw [h0, hs, ← ENNReal.ofReal_div_of_pos (by norm_num : 0 < (30 / 256 : ℝ))] at hm
  norm_num at hm
  exact hm

example : labelDraw data (fun _ _ => 0) = labelPrior 2 1 := by
  unfold labelDraw labelPrior
  congr 1
  funext i
  simp [individualLabelDraw, labelWeight]

example : IsProbabilityMeasure (posterior (K := 1) concentrations data) := by
  exact (structure_no_admixture_gibbs 2 1 2 (fun _ => 1) concentrations
    (by intro l j; norm_num [concentrations]) data).2.2.2.2.2.1

example : (cond (posterior (K := 1) concentrations data) {s | s.1 = labels}).map Prod.snd =
    frequencyDraw concentrations data labels := by
  exact ((structure_no_admixture_gibbs 2 1 2 (fun _ => 1) concentrations
    (by intro l j; norm_num [concentrations]) data).2.2.2.2.2.2.2.1 labels).2

example : ∃ κP κZ : Kernel (Labels 2 1 × Frequencies 1 2 (fun _ => 1))
    (Labels 2 1 × Frequencies 1 2 (fun _ => 1)),
    IsMarkovKernel κP ∧ IsMarkovKernel κZ ∧
      κP (labels, frequencies) {s | s.1 = labels} = 1 ∧
      κZ (labels, frequencies) {s | s.2 = frequencies} = 1 ∧
      Kernel.Invariant (κZ.comp κP) (posterior (K := 1) concentrations data) := by
  obtain ⟨κP, κZ, hp, hz, hP, hZ, _, _, h⟩ :=
    (structure_no_admixture_gibbs 2 1 2 (fun _ => 1) concentrations
      (by intro l j; norm_num [concentrations]) data).2.2.2.2.2.2.2.2.2.2.2
  have := hP
  have := hZ
  refine ⟨κP, κZ, hP, hZ, ?_, ?_, h⟩
  · have hu : κP (labels, frequencies) Set.univ = 1 := measure_univ
    rw [hp, Measure.map_apply (by fun_prop) MeasurableSet.univ] at hu
    rw [hp, Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun measurable_fst measurable_const)]
    simpa using hu
  · have hu : κZ (labels, frequencies) Set.univ = 1 := measure_univ
    rw [hz, Measure.map_apply (by fun_prop) MeasurableSet.univ] at hu
    rw [hz, Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun measurable_snd measurable_const)]
    simpa using hu

end DomainsTest.Biology.StructureNoAdmixture
