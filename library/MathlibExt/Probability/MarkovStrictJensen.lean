/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Jensen

/-!
# Strict convex contraction under an irreducible stochastic matrix

Let `P` be an irreducible row-stochastic matrix with positive diagonal and `q` a positive
stationary vector (`q P = q`). For a strictly convex `H : ℝ → ℝ` and a nonconstant vector `x`,
`∑ i, q i * H ((P x) i) < ∑ i, q i * H (x i)`: averaging by `P` strictly decreases every strictly
convex functional weighted by the stationary distribution.

## Main results

* `StrictConvexOn.sum_mul_map_stochastic_lt`
-/

@[expose] public section

open Finset Matrix

namespace StrictConvexOn

/-- For irreducible stochastic `P` with positive diagonal, positive stationary `q`, strictly convex
`H`, and nonconstant `x`, `∑ i, q i * H (∑ j, P i j * x j) < ∑ i, q i * H (x i)`. -/
theorem sum_mul_map_stochastic_lt {n : ℕ}
    (P : Fin n → Fin n → ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin n, P i j = 1)
    (hP_irred : ∀ i j, ∃ k : ℕ, 0 < ((Matrix.of P) ^ k) i j)
    (hP_diag : ∀ i, 0 < P i i)
    (q : Fin n → ℝ)
    (hq_pos : ∀ i, 0 < q i)
    (hqP : ∀ j, ∑ i : Fin n, q i * P i j = q j)
    (H : ℝ → ℝ)
    (hH : StrictConvexOn ℝ Set.univ H)
    (x : Fin n → ℝ)
    (hx : ∃ i j, x i ≠ x j) :
    ∑ i : Fin n, q i * H (∑ j : Fin n, P i j * x j) <
    ∑ i : Fin n, q i * H (x i) := by
  have hPow_nonneg : ∀ (k : ℕ) (i j : Fin n), (0 : ℝ) ≤ ((Matrix.of P) ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> linarith
    | succ k ih =>
      intro i j
      simp only [pow_succ', Matrix.mul_apply]
      apply Finset.sum_nonneg
      intro m _
      apply mul_nonneg
      · exact hP_nonneg i m
      · exact ih m j
  have hFilterSum : ∀ (i : Fin n) (f : Fin n → ℝ),
      ∑ j ∈ Finset.filter (fun j => 0 < P i j) Finset.univ, P i j * f j =
      ∑ j : Fin n, P i j * f j := by
    intro i f
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    have : P i j = 0 := le_antisymm hj (hP_nonneg i j)
    simp [this]
  have hFilterOne : ∀ (i : Fin n),
      ∑ j ∈ Finset.filter (fun j => 0 < P i j) Finset.univ, P i j = 1 := by
    intro i
    have h : ∑ j ∈ Finset.filter (fun j => 0 < P i j) Finset.univ, P i j =
             ∑ j : Fin n, P i j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj (hP_nonneg i j)
    rw [h, hP_row]
  have hJ_le : ∀ i : Fin n, H (∑ j : Fin n, P i j * x j) ≤ ∑ j : Fin n, P i j * H (x j) := by
    intro i
    have h := hH.convexOn.map_sum_le (t := Finset.univ) (w := P i) (p := x)
      (fun j _ => hP_nonneg i j) (hP_row i) (fun j _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    exact h
  have hSpecial : ∃ i₀ : Fin n, H (∑ j : Fin n, P i₀ j * x j) < ∑ j : Fin n, P i₀ j * H (x j) := by
    suffices hmix : ∃ i₀ : Fin n, ∃ j : Fin n, 0 < P i₀ j ∧ x j ≠ x i₀ by
      obtain ⟨i₀, j₀, hPj₀, hxj₀⟩ := hmix
      refine ⟨i₀, ?_⟩
      let S := Finset.filter (fun j => 0 < P i₀ j) Finset.univ
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_diag i₀⟩
      have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPj₀⟩
      have hS_pos : ∀ j ∈ S, (0 : ℝ) < P i₀ j := fun j hj => (Finset.mem_filter.mp hj).2
      have hS_distinct : ∃ a ∈ S, ∃ b ∈ S, x a ≠ x b := ⟨j₀, hj₀S, i₀, hi₀S, hxj₀⟩
      have hStrict := hH.map_sum_lt (t := S) (w := P i₀) (p := x)
        hS_pos (hFilterOne i₀) (fun j _ => Set.mem_univ _) hS_distinct
      simp only [smul_eq_mul] at hStrict
      have hle : ∑ j ∈ S, P i₀ j * x j = ∑ j : Fin n, P i₀ j * x j := hFilterSum i₀ x
      have hre : ∑ j ∈ S, P i₀ j * H (x j) = ∑ j : Fin n, P i₀ j * H (x j) := hFilterSum i₀ (fun j => H (x j))
      rw [← hle, ← hre]
      exact hStrict
    obtain ⟨a, b, hab⟩ := hx
    by_contra h_no_mix
    have h_preserve : ∀ (i j : Fin n), 0 < P i j → x j = x i := by
      intro i j hPij
      by_contra hne
      exact h_no_mix ⟨i, j, hPij, hne⟩
    have h_zero : ∀ (k : ℕ) (i j : Fin n), x j ≠ x i → ((Matrix.of P) ^ k) i j = 0 := by
      intro k
      induction k with
      | zero =>
        intro i j hne
        simp only [pow_zero, Matrix.one_apply]
        split_ifs with heq
        · subst heq; exact absurd rfl hne
        · rfl
      | succ k ih =>
        intro i j hne
        simp only [pow_succ', Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro m _
        by_cases hxm : x m = x i
        · have : ((Matrix.of P) ^ k) m j = 0 := ih m j (by rw [hxm]; exact hne)
          simp [this]
        · have : P i m = 0 := by
            by_contra hpos
            have hpos' : 0 < P i m := lt_of_le_of_ne (hP_nonneg i m) (Ne.symm hpos)
            exact hxm (h_preserve i m hpos')
          simp [this]
    obtain ⟨k, hk⟩ := hP_irred a b
    have := h_zero k a b (Ne.symm hab)
    linarith
  obtain ⟨i₀, hStrict_i₀⟩ := hSpecial
  have hSum : ∑ i : Fin n, q i * H (∑ j : Fin n, P i j * x j) <
      ∑ i : Fin n, q i * (∑ j : Fin n, P i j * H (x j)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hJ_le i) (le_of_lt (hq_pos i))
    · exact ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hStrict_i₀ (hq_pos i₀)⟩
  have hRHS : ∑ i : Fin n, q i * (∑ j : Fin n, P i j * H (x j)) =
      ∑ j : Fin n, q j * H (x j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext j
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    exact hqP j
  linarith

end StrictConvexOn
