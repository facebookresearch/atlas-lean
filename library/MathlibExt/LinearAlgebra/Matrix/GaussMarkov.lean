/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real

/-!
# A Gauss–Markov inequality for left inverses

Let `X : n → p → ℝ` be a design matrix and `B, A : p → n → ℝ` two left inverses of `X`
(`B X = A X = 1`), where every row combination `zᵀ B` lies in the column space of `X`. Then
`‖zᵀ B‖² ≤ ‖zᵀ A‖²` for every `z`, hence also after multiplying by a noise variance `σ² ≥ 0`. In
the linear model `y = X β + e` with zero-mean uncorrelated errors of variance `σ²`, `B y` and `A y` are linear
unbiased estimators of `β` and the two sides are the variances of `zᵀ B y` and `zᵀ A y`: this is
the Gauss–Markov theorem in coordinates. The proof writes `zᵀ A = zᵀ B + d` with `d ⊥ col X`.
-/

@[expose] public section

namespace Matrix

/-- **Gauss–Markov inequality**: if `B` and `A` are left inverses of `X` and, for every contrast
`z`, the row `(zᵀ B)ᵀ` lies in the column space of `X`, then `σ² ‖zᵀ B‖² ≤ σ² ‖zᵀ A‖²`
for `σ² ≥ 0`. -/
theorem gauss_markov_sum_sq_le
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (X : n → p → ℝ) (B A : p → n → ℝ)
    (hB : ∀ i j, ∑ k, B i k * X k j = if i = j then 1 else 0)
    (hrow : ∀ z : p → ℝ, ∃ c : p → ℝ, ∀ k,
      ∑ i, z i * B i k = ∑ j, X k j * c j)
    (hA : ∀ i j, ∑ k, A i k * X k j = if i = j then 1 else 0)
    (σ2 : ℝ) (hσ2 : 0 ≤ σ2) (z : p → ℝ) :
    σ2 * ∑ k, (∑ i, z i * B i k) ^ 2 ≤
      σ2 * ∑ k, (∑ i, z i * A i k) ^ 2 := by
  classical
  let b : n → ℝ := fun k => ∑ i, z i * B i k
  let d : n → ℝ := fun k => ∑ i, z i * (A i k - B i k)
  obtain ⟨c, hc⟩ := hrow z
  have hb (k : n) : b k = ∑ j, X k j * c j := by
    change (∑ i, z i * B i k) = _
    exact hc k
  have hinner (i j : p) :
      ∑ k, (A i k - B i k) * X k j = 0 := by
    calc
      ∑ k, (A i k - B i k) * X k j =
          ∑ k, (A i k * X k j - B i k * X k j) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = (∑ k, A i k * X k j) - ∑ k, B i k * X k j := by
            rw [Finset.sum_sub_distrib]
      _ = 0 := by
            rw [hA i j, hB i j]
            ring
  have hdx (j : p) : ∑ k, d k * X k j = 0 := by
    calc
      ∑ k, d k * X k j =
          ∑ k, (∑ i, z i * (A i k - B i k)) * X k j := by
            rfl
      _ = ∑ k, ∑ i, (z i * (A i k - B i k)) * X k j := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_mul]
      _ = ∑ i, ∑ k, (z i * (A i k - B i k)) * X k j := by
            rw [Finset.sum_comm]
      _ = ∑ i, z i * (∑ k, (A i k - B i k) * X k j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = 0 := by
            simp [hinner]
  have hortho : ∑ k, b k * d k = 0 := by
    calc
      ∑ k, b k * d k =
          ∑ k, (∑ j, X k j * c j) * d k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [hb k]
      _ = ∑ k, ∑ j, (X k j * c j) * d k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_mul]
      _ = ∑ j, ∑ k, (X k j * c j) * d k := by
            rw [Finset.sum_comm]
      _ = ∑ j, c j * (∑ k, d k * X k j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = 0 := by
            simp [hdx]
  have had (k : n) :
      ∑ i, z i * A i k = b k + d k := by
    calc
      ∑ i, z i * A i k =
          ∑ i, (z i * B i k + z i * (A i k - B i k)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = (∑ i, z i * B i k) +
          ∑ i, z i * (A i k - B i k) := by
            rw [Finset.sum_add_distrib]
      _ = b k + d k := by
            rfl
  have hsquares :
      ∑ k, (b k + d k) ^ 2 =
        (∑ k, (b k) ^ 2) + ∑ k, (d k) ^ 2 := by
    calc
      ∑ k, (b k + d k) ^ 2 =
          ∑ k, ((b k) ^ 2 + (2 * (b k * d k) + (d k) ^ 2)) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = (∑ k, (b k) ^ 2) +
          ∑ k, (2 * (b k * d k) + (d k) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ k, (b k) ^ 2) +
          ((∑ k, 2 * (b k * d k)) + ∑ k, (d k) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ k, (b k) ^ 2) +
          (2 * (∑ k, b k * d k) + ∑ k, (d k) ^ 2) := by
            rw [← Finset.mul_sum]
      _ = (∑ k, (b k) ^ 2) + ∑ k, (d k) ^ 2 := by
            rw [hortho]
            ring
  have hdnonneg : 0 ≤ ∑ k, (d k) ^ 2 := by
    exact Finset.sum_nonneg (fun k hk => sq_nonneg (d k))
  have hcore :
      ∑ k, (∑ i, z i * B i k) ^ 2 ≤
        ∑ k, (∑ i, z i * A i k) ^ 2 := by
    calc
      ∑ k, (∑ i, z i * B i k) ^ 2 =
          ∑ k, (b k) ^ 2 := by
            rfl
      _ ≤ (∑ k, (b k) ^ 2) + ∑ k, (d k) ^ 2 :=
        le_add_of_nonneg_right hdnonneg
      _ = ∑ k, (b k + d k) ^ 2 := hsquares.symm
      _ = ∑ k, (∑ i, z i * A i k) ^ 2 := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [had k]
  exact mul_le_mul_of_nonneg_left hcore hσ2
end Matrix
