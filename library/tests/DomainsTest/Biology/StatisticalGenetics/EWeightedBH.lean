/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.StatisticalGenetics.EWeightedBH

/-!
# Boundary cases for e-weighted Benjamini–Hochberg
-/

open Domains.Biology.StatisticalGenetics
open MathlibExt.Probability.Statistics.MultipleTesting
open WantedExt.Biology.QuotientCombinerWanted
open MeasureTheory
open scoped ENNReal

-- A zero weight clips a positive p-value to one, but 0/0 is zero.
example : (0 : Fin 1) ∉ epBHRejections (1 / 2) (fun _ => 1) (fun _ => 0) := by
  intro h
  have ht := le_of_mem_bhRejections (by norm_num : (0 : ℝ) ≤ 1 / 2) h
  norm_num [quotientCombiner] at ht

example : (0 : Fin 1) ∈ epBHRejections 0 (fun _ => 0) (fun _ => 0) := by
  simp [epBHRejections, bhRejections, quotientCombiner]

-- Infinite weights are allowed off the null set.
example : (0 : Fin 1) ∈ epBHRejections 0 (fun _ => 1) (fun _ => ∞) := by
  simp [epBHRejections, bhRejections, quotientCombiner]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Fin 2 → unitInterval) (hP : Measurable P) :
    ∫ ω, falseDiscoveryProportion ∅ (epBHRejections (1 / 2) (P ω) (fun _ => ∞)) ∂μ ≤ 0 := by
  have hdep : IsThresholdPRDSOn μ P ∅ := by simp [IsThresholdPRDSOn]
  simpa using integral_fdp_epBH_le_of_fixed_weights μ P hP ∅ hdep (by simp)
    (fun _ => ∞) (by simp) (q := 1 / 2) (by norm_num) (by norm_num)
