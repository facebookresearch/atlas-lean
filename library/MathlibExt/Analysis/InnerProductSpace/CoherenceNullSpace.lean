/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Null vectors of a coherent family of unit vectors

Let `a i` be unit vectors in a real inner product space with mutual coherence at most `M > 0`
(`|⟪a i, a j⟫| ≤ M` for `i ≠ j`). If `∑ i, v i • a i = 0`, then every coefficient satisfies
`(1 + 1 / M) * |v k| ≤ ∑ i, |v i|`. This is the coherence form of the null space property used in
sparse recovery.

## Main results

* `abs_mul_one_add_inv_le_sum_abs_of_sum_smul_eq_zero`: the bound.
-/

@[expose] public section

open Finset

/-- If a finite real family of unit vectors `a i` in a real inner product space has pairwise inner
products bounded by `M > 0` in absolute value and `∑ i, v i • a i = 0`, then
`(1 + 1 / M) * |v k| ≤ ∑ i, |v i|` for every `k`. -/
theorem abs_mul_one_add_inv_le_sum_abs_of_sum_smul_eq_zero {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (ha_unit : ∀ i, ‖a i‖ = 1) (M : ℝ) (hM : 0 < M)
    (hM_coh : ∀ i j : ι, i ≠ j → |@inner ℝ E _ (a i) (a j)| ≤ M)
    (v : ι → ℝ) (hv_null : ∑ i, v i • a i = 0) :
    ∀ k : ι, (1 + 1 / M) * |v k| ≤ ∑ i, |v i| := by
  classical
  intro k
  have h_inner_zero : @inner ℝ E _ (∑ i : ι, v i • a i) (a k) = 0 := by
    rw [hv_null]; exact inner_zero_left (a k)
  have h_expand : ∑ i : ι, v i * @inner ℝ E _ (a i) (a k) = 0 := by
    have h1 : @inner ℝ E _ (∑ i : ι, v i • a i) (a k) =
        ∑ i : ι, @inner ℝ E _ (v i • a i) (a k) := by
      rw [sum_inner]
    simp_rw [real_inner_smul_left] at h1
    linarith
  have h_self : @inner ℝ E _ (a k) (a k) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hk := ha_unit k
    rw [hk]; ring
  have h_erase_sum : ∑ i ∈ Finset.univ.erase k, v i * @inner ℝ E _ (a i) (a k) = -(v k) := by
    have hsub := Finset.sum_erase_eq_sub (f := fun i => v i * @inner ℝ E _ (a i) (a k))
      (Finset.mem_univ k)
    have : ∑ i ∈ Finset.univ.erase k, v i * @inner ℝ E _ (a i) (a k) =
      (∑ i : ι, v i * @inner ℝ E _ (a i) (a k)) - v k * @inner ℝ E _ (a k) (a k) := hsub
    rw [h_expand, h_self] at this
    linarith
  have h_abs_vk : |v k| ≤ M * ∑ i ∈ Finset.univ.erase k, |v i| := by
    have heq : |v k| = |∑ i ∈ Finset.univ.erase k, v i * @inner ℝ E _ (a i) (a k)| := by
      rw [h_erase_sum, abs_neg]
    rw [heq]
    calc |∑ i ∈ Finset.univ.erase k, v i * @inner ℝ E _ (a i) (a k)|
        ≤ ∑ i ∈ Finset.univ.erase k, |v i * @inner ℝ E _ (a i) (a k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.erase k, (|v i| * |@inner ℝ E _ (a i) (a k)|) := by
          congr 1; ext i; exact abs_mul _ _
      _ ≤ ∑ i ∈ Finset.univ.erase k, (|v i| * M) := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left (hM_coh i k (Finset.ne_of_mem_erase hi)) (abs_nonneg _)
      _ = M * ∑ i ∈ Finset.univ.erase k, |v i| := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
  have h_sum_erase : ∑ i ∈ Finset.univ.erase k, |v i| = (∑ i : ι, |v i|) - |v k| := by
    have := Finset.sum_erase_eq_sub (f := fun i => |v i|) (Finset.mem_univ k)
    linarith
  have h_ineq2 : (1 + M) * |v k| ≤ M * ∑ i : ι, |v i| := by
    nlinarith [h_abs_vk, h_sum_erase, abs_nonneg (v k)]
  have hkey : (1 + 1 / M) * |v k| = (1 + M) * |v k| / M := by
    field_simp; ring
  rw [hkey]
  rw [div_le_iff₀ hM]
  linarith
