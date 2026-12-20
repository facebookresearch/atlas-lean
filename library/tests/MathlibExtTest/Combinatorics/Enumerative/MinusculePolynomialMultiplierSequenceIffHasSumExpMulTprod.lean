/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIffHasSumExpMulTprod

/-! # Tests for the Pólya–Schur transcendental characterization -/

open Polynomial

private theorem geometric_multiplier : ∀ p : ℝ[X], p.Splits →
    (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * (2 : ℝ) ^ k) * X ^ k).Splits := by
  intro p hp
  have heq : (∑ k ∈ Finset.range (p.natDegree + 1),
      C (p.coeff k * (2 : ℝ) ^ k) * X ^ k) = p.comp (C 2 * X) := by
    classical
    ext k
    rw [comp_C_mul_X_coeff]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [heq]
  exact hp.comp_of_natDegree_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)

example : ∃ (γ : ℝ) (α : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ Summable α ∧
    ∀ x : ℝ, HasSum (fun n => (2 : ℝ) ^ n / n.factorial * x ^ n)
      ((2 : ℝ) ^ 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x)) := by
  refine ⟨2, fun _ => 0, by norm_num, fun _ => le_rfl, summable_zero, ?_⟩
  intro x
  have hs : HasSum (fun n : ℕ => (2 * x) ^ n / n.factorial) (Real.exp (2 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * x)
  simpa only [zero_mul, add_zero, tprod_one, pow_zero, one_mul, mul_one, mul_pow,
    mul_div_right_comm] using hs

private def affineWeights (n : ℕ) : ℝ := 2 ^ n + n * 2 ^ (n - 1)

private theorem affineWeights_representation :
    ∃ (γ : ℝ) (α : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∀ x : ℝ,
      HasSum (fun n => affineWeights n / n.factorial * x ^ n)
        (affineWeights 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x)) := by
  refine ⟨2, fun i => if i = 0 then 1 else 0, by norm_num,
    fun i => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  · intro x
    have he : HasSum (fun n : ℕ => (2 : ℝ) ^ n / n.factorial * x ^ n)
        (Real.exp (2 * x)) := by
      have hs : HasSum (fun n : ℕ => (2 * x) ^ n / n.factorial)
          (Real.exp (2 * x)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (2 * x)
      simpa only [mul_pow, mul_div_right_comm] using hs
    have hw : HasSum (fun n : ℕ => (n : ℝ) * 2 ^ (n - 1) / n.factorial * x ^ n)
        (x * Real.exp (2 * x)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
      refine (he.mul_left x).congr_fun fun n => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
      field_simp
    have hp : (∏' i : ℕ, (1 + (if i = 0 then (1 : ℝ) else 0) * x)) = 1 + x := by
      rw [tprod_eq_prod (s := {0})]
      · simp
      · intro i hi
        simp only [Finset.mem_singleton] at hi
        simp [hi]
    rw [hp]
    convert he.add hw using 1
    · funext n
      simp only [affineWeights]
      ring
    · simp only [affineWeights, pow_zero, Nat.cast_zero, zero_mul, add_zero]
      ring

example : affineWeights 0 = 1 ∧ affineWeights 1 = 3 ∧ affineWeights 2 = 8 := by
  norm_num [affineWeights]

example : ∀ x : ℝ, Summable (fun n => affineWeights n / n.factorial * x ^ n) := by
  obtain ⟨γ, α, _, _, _, h⟩ := affineWeights_representation
  intro x
  exact (h x).summable

example : ∃ (γ : ℝ) (α : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ Summable α ∧
    ∀ x : ℝ, HasSum (fun n => (2 : ℝ) ^ n / n.factorial * x ^ n)
      ((2 : ℝ) ^ 0 * Real.exp (γ * x) * ∏' i, (1 + α i * x)) := by
  exact (MetaMathlibExt.multiplier_sequence_iff_hasSum_exp_mul_tprod
    (fun n => (2 : ℝ) ^ n) (fun n => pow_nonneg (by norm_num) n) (by norm_num)).mp
      geometric_multiplier

example (p : ℝ[X]) (hp : p.Splits) :
    (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * affineWeights k) * X ^ k).Splits := by
  have ht : ∀ k, 0 ≤ affineWeights k := by intro k; unfold affineWeights; positivity
  have ht0 : affineWeights 0 ≠ 0 := by norm_num [affineWeights]
  exact ((MetaMathlibExt.multiplier_sequence_iff_hasSum_exp_mul_tprod affineWeights ht ht0).mpr
    affineWeights_representation) p hp
