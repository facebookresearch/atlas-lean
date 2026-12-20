/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Norm bounds for coherent families of unit vectors

Let `v 0, …, v (L-1)` be unit vectors in a complex inner product space with mutual coherence at most
`ε ≥ 0` (`‖⟪v i, v j⟫‖ ≤ ε` for `i ≠ j`). Then for all coefficients `x`,
`|‖∑ x i • v i‖² - ∑ ‖x i‖²| ≤ L ε ∑ ‖x i‖²` (a Gershgorin-type restricted-isometry bound).

## Main declarations

* `abs_norm_sum_smul_sq_sub_le_of_coherence`
-/

@[expose] public section

open Finset BigOperators Complex

/-- For `ε ≥ 0` and unit vectors with pairwise `‖⟪v i, v j⟫‖ ≤ ε`,
`|‖∑ x i • v i‖² - ∑ ‖x i‖²| ≤ L ε ∑ ‖x i‖²`. -/
theorem abs_norm_sum_smul_sq_sub_le_of_coherence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    (L : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (v : Fin L → E) (x : Fin L → ℂ)
    (hv : ∀ i, ‖v i‖ = 1)
    (hcoh : ∀ i j, i ≠ j → ‖@inner ℂ E _ (v i) (v j)‖ ≤ ε) :
    |‖∑ i : Fin L, x i • v i‖ ^ 2 - ∑ i : Fin L, ‖x i‖ ^ 2| ≤
    (L : ℝ) * ε * ∑ i : Fin L, ‖x i‖ ^ 2 := by
  have norm_sq_expand : ‖∑ i : Fin L, x i • v i‖ ^ 2 =
      (∑ i : Fin L, ∑ j : Fin L,
        starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)).re := by
    have h1 : ‖∑ i : Fin L, x i • v i‖ ^ 2 =
        (@inner ℂ E _ (∑ i, x i • v i) (∑ i, x i • v i)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h1]
    congr 1
    rw [sum_inner]
    congr 1; ext i
    rw [inner_sum]
    congr 1; ext j
    rw [inner_smul_left, inner_smul_right]
    ring
  have diag_eq : ∀ i : Fin L,
      (starRingEnd ℂ (x i) * x i * @inner ℂ E _ (v i) (v i)).re = ‖x i‖ ^ 2 := by
    intro i
    have hvi : @inner ℂ E _ (v i) (v i) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hv i]
      norm_num
    rw [hvi, mul_one]
    have hconj := @RCLike.conj_mul ℂ _ (x i)
    rw [hconj]
    norm_cast
  have diff_eq : ‖∑ i : Fin L, x i • v i‖ ^ 2 - ∑ i : Fin L, ‖x i‖ ^ 2 =
      (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)).re := by
    rw [norm_sq_expand]
    have hsplit : (∑ i : Fin L, ∑ j : Fin L,
        starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)) =
        (∑ i : Fin L, starRingEnd ℂ (x i) * x i * @inner ℂ E _ (v i) (v i)) +
        (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)) := by
      rw [← Finset.sum_add_distrib]
      congr 1; ext i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hsplit, Complex.add_re]
    have hdiag : (∑ i : Fin L, starRingEnd ℂ (x i) * x i * @inner ℂ E _ (v i) (v i)).re =
        ∑ i : Fin L, ‖x i‖ ^ 2 := by
      have hre : (∑ i : Fin L, starRingEnd ℂ (x i) * x i * @inner ℂ E _ (v i) (v i)).re =
          ∑ i : Fin L, (starRingEnd ℂ (x i) * x i * @inner ℂ E _ (v i) (v i)).re :=
        map_sum Complex.reAddGroupHom _ _
      rw [hre]
      exact Finset.sum_congr rfl (fun i _ => diag_eq i)
    linarith
  rw [diff_eq]
  have bound : |(∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
      starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)).re| ≤
      ε * (∑ i : Fin L, ‖x i‖) ^ 2 := by
    calc |(∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)).re|
        ≤ ‖(∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin L, ‖∑ j ∈ Finset.univ.erase i,
          starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
          ‖starRingEnd ℂ (x i) * x j * @inner ℂ E _ (v i) (v j)‖ := by
          gcongr with i
          exact norm_sum_le _ _
      _ ≤ ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i‖ * ‖x j‖ * ε := by
          gcongr with i _ j hj
          rw [norm_mul, norm_mul]
          have hconj : ‖starRingEnd ℂ (x i)‖ = ‖x i‖ := RCLike.norm_conj _
          rw [hconj]
          gcongr
          exact hcoh i j (Finset.ne_of_mem_erase hj).symm
      _ = ε * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i‖ * ‖x j‖ := by
          simp_rw [Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
      _ ≤ ε * ∑ i : Fin L, ∑ j : Fin L, ‖x i‖ * ‖x j‖ := by
          apply mul_le_mul_of_nonneg_left _ hε
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro j _ _; positivity
      _ = ε * (∑ i : Fin L, ‖x i‖) ^ 2 := by
          congr 1; rw [sq, Finset.sum_mul_sum]
  have cs : (∑ i : Fin L, ‖x i‖) ^ 2 ≤ (L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
    have h := @sq_sum_le_card_mul_sum_sq (Fin L) ℝ _ _ _ _ Finset.univ (fun i => ‖x i‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc |_| ≤ ε * (∑ i : Fin L, ‖x i‖) ^ 2 := bound
    _ ≤ ε * ((L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left cs hε
    _ = (L : ℝ) * ε * ∑ i : Fin L, ‖x i‖ ^ 2 := by ring
