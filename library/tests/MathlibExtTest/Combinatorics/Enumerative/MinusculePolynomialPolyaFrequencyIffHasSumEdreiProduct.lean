/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Exponential
public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialPolyaFrequencyIffHasSumEdreiProduct

/-!
# Tests for the Aissen–Schoenberg–Whitney–Edrei theorem

The three kinds of factor (a pole, an exponential, zeros) are checked on concrete sequences, a
sequence with a negative minor is shown to have no factorization, and the forward direction gives
convergence near `0` for every Pólya frequency sequence.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialPolyaFrequencyIffHasSumEdreiProduct

open MetaMathlibExt

/-- One pole: the sequence `2 ^ n`, with generating function `1 / (1 - 2 x)`. -/
example : Matrix.HasNonnegativeMinors
    (Matrix.of fun n k : ℕ => if k ≤ n then (2 : ℝ) ^ (n - k) else 0) := by
  refine (polyaFrequency_iff_hasSum_edrei_product (fun n => (2 : ℝ) ^ n) (fun n => by positivity)
    (by norm_num)).2 ⟨0, fun _ => 0, fun i => if i = 0 then 2 else 0, le_rfl, fun _ => le_rfl,
      fun i => by beta_reduce; split_ifs <;> norm_num, ?_, 1 / 2, by norm_num, fun x hx => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
    have : i ≠ 0 := by simpa using hi
    simp [this]
  · have h1 : ∏' i : ℕ, (1 - (if i = 0 then (2 : ℝ) else 0) * x) = 1 - 2 * x := by
      rw [tprod_eq_prod (s := {0})]
      · simp
      · intro i hi
        have : i ≠ 0 := by simpa using hi
        simp [this]
    have h2 : |2 * x| < 1 := by
      rw [abs_mul, abs_two]
      linarith
    have h3 := hasSum_geometric_of_abs_lt_one h2
    simp only [mul_pow] at h3
    beta_reduce
    rw [h1]
    simpa using h3

/-- An exponential factor: the sequence `3 ^ n / n!`, with generating function `exp (3 x)`. -/
example : Matrix.HasNonnegativeMinors
    (Matrix.of fun n k : ℕ => if k ≤ n then (3 : ℝ) ^ (n - k) / (n - k).factorial else 0) := by
  refine (polyaFrequency_iff_hasSum_edrei_product (fun n => (3 : ℝ) ^ n / n.factorial)
    (fun n => by positivity) (by norm_num)).2 ⟨3, fun _ => 0, fun _ => 0, by norm_num,
      fun _ => le_rfl, fun _ => le_rfl, by simp, 1, one_pos, fun x _ => ?_⟩
  have h := NormedSpace.expSeries_div_hasSum_exp (3 * x)
  rw [← Real.exp_eq_exp_ℝ] at h
  have e : ∀ n : ℕ, (3 : ℝ) ^ n / n.factorial * x ^ n = (3 * x) ^ n / n.factorial := fun n => by
    rw [mul_pow]
    ring
  simpa [e] using h

/-- Two zeros: the coefficients of `(1 + x) (1 + 2 x) = 1 + 3 x + 2 x ^ 2`. -/
example : Matrix.HasNonnegativeMinors (Matrix.of fun n k : ℕ =>
    if k ≤ n then (fun j => if j = 0 then (1 : ℝ) else if j = 1 then 3 else if j = 2 then 2 else 0)
      (n - k) else 0) := by
  refine (polyaFrequency_iff_hasSum_edrei_product
    (fun j => if j = 0 then (1 : ℝ) else if j = 1 then 3 else if j = 2 then 2 else 0)
    (fun n => by split_ifs <;> norm_num) (by norm_num)).2
      ⟨0, fun i => if i = 0 then 1 else if i = 1 then 2 else 0, fun _ => 0, le_rfl,
        fun i => by beta_reduce; split_ifs <;> norm_num, fun _ => le_rfl, ?_, 1, one_pos,
        fun x _ => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun i hi => ?_
    have : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
    simp [this.1, this.2]
  · have h1 : ∏' i : ℕ, (1 + (if i = 0 then (1 : ℝ) else if i = 1 then 2 else 0) * x) =
        (1 + x) * (1 + 2 * x) := by
      rw [tprod_eq_prod (s := {0, 1})]
      · simp
      · intro i hi
        have : i ≠ 0 ∧ i ≠ 1 := by simpa using hi
        simp [this.1, this.2]
    have h2 : HasSum (fun n : ℕ =>
        (if n = 0 then (1 : ℝ) else if n = 1 then 3 else if n = 2 then 2 else 0) * x ^ n)
        (∑ n ∈ Finset.range 3,
          (if n = 0 then (1 : ℝ) else if n = 1 then 3 else if n = 2 then 2 else 0) * x ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by
        have : 3 ≤ n := by simpa using hn
        simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
    have h3 : (1 + x) * (1 + 2 * x) = 1 + 3 * x + 2 * x ^ 2 := by ring
    beta_reduce
    rw [h1, h3]
    simpa [Finset.sum_range_succ] using h2

/-- The sequence `1, 1, 1, 0, 0, …` has the minor `-1` in rows `1, 2, 3` and columns `0, 1, 2`, so
`1 + x + x ^ 2` has no factorization of the stated form. -/
example : ¬ ∃ (γ : ℝ) (α β : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
    Summable (fun i => α i + β i) ∧ ∃ ε > 0, ∀ x : ℝ, |x| < ε →
      HasSum (fun n => (if n ≤ 2 then (1 : ℝ) else 0) * x ^ n)
        ((if 0 ≤ 2 then (1 : ℝ) else 0) * Real.exp (γ * x) * (∏' i, (1 + α i * x)) /
          ∏' i, (1 - β i * x)) := by
  intro h
  have h1 := (polyaFrequency_iff_hasSum_edrei_product (fun n => if n ≤ 2 then (1 : ℝ) else 0)
    (fun n => by split_ifs <;> norm_num) (by norm_num)).2 h
  have h2 := h1 3 (fun i => (i : ℕ) + 1) (fun i => (i : ℕ))
    (fun a b hab => Nat.add_lt_add_right hab 1) (fun a b hab => hab)
  rw [Matrix.det_fin_three] at h2
  norm_num [Matrix.submatrix_apply, Matrix.of_apply] at h2

/-- The generating function of a Pólya frequency sequence converges near `0`. -/
example (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha0 : a 0 ≠ 0)
    (h : Matrix.HasNonnegativeMinors
      (Matrix.of fun n k : ℕ => if k ≤ n then a (n - k) else 0)) :
    ∃ ε > 0, ∀ x : ℝ, |x| < ε → Summable fun n => a n * x ^ n := by
  obtain ⟨_, _, _, _, _, _, _, ε, hε, H⟩ :=
    (polyaFrequency_iff_hasSum_edrei_product a ha ha0).1 h
  exact ⟨ε, hε, fun x hx => (H x hx).summable⟩

end MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialPolyaFrequencyIffHasSumEdreiProduct
