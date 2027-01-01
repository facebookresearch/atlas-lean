/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Binary checks of ideal adsorbed solution theory -/

open Chemistry.Amounts (moleFraction)
open Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory
open MeasureTheory
open scoped BigOperators

-- For nonzero total loading and nonzero fractions, the encoding agrees with sum-to-one.
example {ι : Type*} [Fintype ι] {q x : ι → ℝ} {qₜ : ℝ} (hq : ∀ i, q i = x i * qₜ)
    (ht : qₜ ≠ 0) (i₀ : ι) (hx₀ : x i₀ ≠ 0) :
    (∀ i, x i = moleFraction q i) ↔ (∑ i, x i) = 1 := by
  constructor
  · intro hx
    have hn : (∑ i, q i) ≠ 0 := by
      intro hz
      exact hx₀ (by simpa [moleFraction, hz] using hx i₀)
    calc
      (∑ i, x i) = ∑ i, moleFraction q i := Finset.sum_congr rfl fun i _ ↦ hx i
      _ = 1 := by simp [moleFraction, ← Finset.sum_div, hn]
  · intro h i
    have hs : (∑ j, q j) = qₜ := by simp only [hq, ← Finset.sum_mul, h, one_mul]
    simp [moleFraction, hs, hq i, ht]

-- Both Henry isotherms have slope one. The two equal partial fugacities give an equimolar solution.
example : IsIASTSolution (ι := Fin 2) (fun _ t ↦ t) (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (fun _ ↦ 2) 2 (fun _ ↦ 1) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [Set.mem_Ioc]
  · intro i t ht
    exact ht.1.le
  · intro i
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    intro t ht
    exact (div_self ht.1.ne').symm
  · intro i
    norm_num
  · intro i j
    rfl
  · norm_num [Fin.sum_univ_two]
  · intro i
    norm_num
  · intro i
    norm_num [moleFraction, Fin.sum_univ_two]

-- The altered fractions satisfy the fugacity and loading equations but are not normalized.
example : ¬ IsIASTSolution (ι := Fin 2) (fun _ t ↦ t) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4)
    (fun _ ↦ 2) 4 (fun _ ↦ 1) := by
  rintro ⟨_, _, _, _, _, _, _, _, hx⟩
  have h := hx 0
  norm_num [moleFraction, Fin.sum_univ_two] at h
