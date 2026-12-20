/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regression checks for the constants of the HDP homozygosity central limit theorem

The homozygosity of two equally frequent alleles; Feng–Paguyo's scale `f(β; 2, r)`; and their
closed form of the limiting variance for `m = 2` (Remark (d) after Theorem 1.1),
`σ_c² = 2 - 2 (c² - c - 1) / (c (c + 1)²)`, which is positive. -/

namespace DomainsTest.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity

open Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity Finset

/-- Two alleles of frequency `1/2`: the homozygosity is `1/2`. -/
example : homozygosity 2 (fun i ↦ if i < 2 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
  rw [homozygosity, tsum_eq_sum (s := range 2) fun i hi ↦ by simp_all]
  norm_num [Finset.sum_range_succ]

/-- `f(β; 2, r) = β⁻¹ (1 + r⁻¹)`. -/
example (β r : ℝ) : hdpHomozygosityScale 2 β r = (1 + 1 / r) / β := by
  have h21 : Nat.stirlingFirst 2 1 = 1 := by decide
  have h22 : Nat.stirlingFirst 2 2 = 1 := by decide
  rw [hdpHomozygosityScale, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
  simp [h21, h22]

/-- Feng–Paguyo's closed form of `σ_c²` for `m = 2` and `c > 0` (Remark (d) after
Theorem 1.1). -/
theorem hdpHomozygosityVariance_two {c : ℝ} (hc : 0 < c) :
    hdpHomozygosityVariance 2 c = 2 - 2 * (c ^ 2 - c - 1) / (c * (c + 1) ^ 2) := by
  have h21 : Nat.stirlingFirst 2 1 = 1 := by decide
  have h22 : Nat.stirlingFirst 2 2 = 1 := by decide
  have h41 : Nat.stirlingFirst 4 1 = 6 := by decide
  have h42 : Nat.stirlingFirst 4 2 = 11 := by decide
  have h43 : Nat.stirlingFirst 4 3 = 6 := by decide
  have h44 : Nat.stirlingFirst 4 4 = 1 := by decide
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hdpHomozygosityVariance, show 2 * 2 = 4 by rfl,
    show (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide,
    show (Icc 1 2 : Finset ℕ) = {1, 2} by decide]
  simp [Finset.sum_insert, h21, h22, h41, h42, h43, h44]
  norm_num [hG3, hG4]
  field_simp
  ring

/-- For `m = 2` and `c > 0` the limiting variance is positive. -/
example {c : ℝ} (hc : 0 < c) : 0 < hdpHomozygosityVariance 2 c := by
  rw [hdpHomozygosityVariance_two hc]
  have h : 2 * (c ^ 2 - c - 1) / (c * (c + 1) ^ 2) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg c, pow_pos hc 3]
  linarith

end DomainsTest.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity
