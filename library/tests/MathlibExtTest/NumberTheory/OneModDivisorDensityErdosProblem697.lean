/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697
import MathlibExt.NumberTheory.OneModDivisorDensity.Harmonic
import MathlibExt.NumberTheory.OneModDivisorDensity.FiniteAverage
import MathlibExt.NumberTheory.OneModDivisorDensity.CoverageAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for bounded divisors congruent to one

The cutoff $5$ modulo $2$ admits $3$ but excludes $5$ itself. Divisibility by both $2$ and
$3$ contributes the product of their individual weights at residue zero modulo $6$.
-/

open MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted
open MathlibExt.NumberTheory.OneModDivisorDensity

private noncomputable def cutoffExponent : ℝ := Real.log (Real.log 5) / Real.log 2

private theorem cutoff_eq : Real.exp ((2 : ℝ) ^ cutoffExponent) = 5 := by
  have h : Real.log 2 * cutoffExponent = Real.log (Real.log 5) := by
    unfold cutoffExponent
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [Real.rpow_def_of_pos (by norm_num), h, Real.exp_log (Real.log_pos (by norm_num)),
    Real.exp_log (by norm_num)]

private theorem only_three {d : ℕ} (hc : d ≡ 1 [MOD 2]) (hd : 1 < d)
    (hX : (d : ℝ) < Real.exp ((2 : ℝ) ^ cutoffExponent)) : d = 3 := by
  rw [cutoff_eq] at hX
  have hd5 : d < 5 := by exact_mod_cast hX
  change d % 2 = 1 % 2 at hc
  omega

example : 5 ∉ oneModDivisible 2 cutoffExponent := by
  rintro ⟨d, hc, hd, hX, hdvd⟩
  rw [only_three hc hd hX] at hdvd
  exact (by decide : ¬ 3 ∣ 5) hdvd

example : oneModDensity 2 cutoffExponent = 1 / 3 := by
  rw [oneModDensity_eq_period (L := 3) (by decide) (fun d hc hd hX ↦ by
    rw [only_three hc hd hX])]
  have h : oneModDivisible 2 cutoffExponent ∩ Set.Iio 3 = {0} := by
    ext n
    constructor
    · rintro ⟨⟨d, hc, hd, hX, hdvd⟩, hn⟩
      rw [only_three hc hd hX] at hdvd
      change n < 3 at hn
      exact Set.mem_singleton_iff.mpr (by omega)
    · rintro rfl
      refine ⟨⟨3, by decide, by decide, ?_, dvd_zero _⟩, by decide⟩
      change (3 : ℝ) < Real.exp (2 ^ cutoffExponent)
      rw [cutoff_eq]
      norm_num
  simp [h]

example : oneModDensity 2 0 = 0 := by
  simp [oneModDensity, oneModDivisible_eq_empty_of_nonpos (by decide : 2 ≤ 2) le_rfl]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

example : (∑ n ∈ Finset.range 6, ∏ p ∈ ({2, 3} : Finset ℕ) with p ∣ n, (2 : ℝ)) / 6 = 2 := by
  have h := mean_prod_prime_divisors (s := {2, 3}) (Q := 6) (by decide) (by decide) (by decide)
    (fun _ ↦ (2 : ℝ))
  norm_num at h ⊢
  exact h

private theorem selected_at_six : ({2, 3} : Finset ℕ).filter (· ∣ 6) = {2, 3} := by decide

example : missingAbove 5 {2, 3} 4 6 = {4} := by
  have hb : (4 : ℝ) ≤ 2 ^ ({2, 3} : Finset ℕ).card := by
    rw [show ({2, 3} : Finset ℕ).card = 2 by decide]
    norm_num
  simp only [missingAbove, selected_at_six, hb, ite_true]
  decide

example : missingAbove 5 {2, 3} 5 6 = ∅ := by
  have hb : ¬ (5 : ℝ) ≤ 2 ^ ({2, 3} : Finset ℕ).card := by
    rw [show ({2, 3} : Finset ℕ).card = 2 by decide]
    norm_num
  simp only [missingAbove, selected_at_six, hb, ite_false]

open Filter in
open scoped Topology in
example : Tendsto (fun m : ℕ ↦ oneModDensity m 1) atTop (𝓝 0) := by
  apply oneModDivisorDensityThreshold_holds.1
  rw [lt_div_iff₀ (Real.log_pos one_lt_two), one_mul]
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

open Filter in
open scoped Topology in
example : Tendsto (fun m : ℕ ↦ oneModDensity m 2) atTop (𝓝 1) := by
  apply oneModDivisorDensityThreshold_holds.2
  rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h
  linarith
