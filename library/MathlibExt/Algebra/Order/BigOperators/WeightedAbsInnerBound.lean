/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# A Bombieri-type bound for sums of absolute inner products

For nonnegative weights `w` on a finite type `κ`, vectors `a i : κ → ℝ` and a vector `φ` of norm at
most `1` for the weighted inner product `⟨f, g⟩_w = ∑ x, w x * f x * g x` (that is,
`∑ x, w x * φ x ^ 2 ≤ 1`), `(∑ i, |⟨a i, φ⟩_w|) ^ 2 ≤ ∑ i, ∑ j, |⟨a i, a j⟩_w|`. The usual
statement for a unit vector `φ` (`∑ x, w x * φ x ^ 2 = 1`) is the special case. Choosing signs
`ε i` with `|⟨a i, φ⟩_w| = ε i ⟨a i, φ⟩_w`, the left side is `⟨∑ ε i a i, φ⟩_w ^ 2`, which
Cauchy–Schwarz bounds by `‖∑ ε i a i‖_w ^ 2 ‖φ‖_w ^ 2 ≤ ‖∑ ε i a i‖_w ^ 2 ≤ ∑ i j |⟨a i, a j⟩_w|`.

## Main results

* `Finset.sq_sum_abs_weighted_inner_le`
-/

@[expose] public section

namespace Finset

/-- If `w ≥ 0` and `∑ x, w x * φ x ^ 2 ≤ 1`, then
`(∑ i, |∑ x, w x * a i x * φ x|) ^ 2 ≤ ∑ i, ∑ j, |∑ x, w x * a i x * a j x|`. The unit-vector case
`∑ x, w x * φ x ^ 2 = 1` is the special case. -/
theorem sq_sum_abs_weighted_inner_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a : ι → κ → ℝ) (φ : κ → ℝ)
    (hφ : ∑ x, w x * (φ x) ^ 2 ≤ 1) :
    (∑ i, |∑ x, w x * a i x * φ x|) ^ 2 ≤
      ∑ i, ∑ j, |∑ x, w x * a i x * a j x| := by
  let b : ι → ℝ := fun i => ∑ x, w x * a i x * φ x
  let σ : ι → ℝ := fun i => if 0 ≤ b i then 1 else -1
  let g : κ → ℝ := fun x => ∑ i, σ i * a i x
  let S : ℝ := ∑ i, |b i|
  let c : ι → ι → ℝ := fun i j => ∑ x, w x * a i x * a j x
  have hσ (i : ι) : σ i * b i = |b i| := by
    by_cases h : 0 ≤ b i
    · simp [σ, h, abs_of_nonneg h]
    · have h' : b i ≤ 0 := le_of_not_ge h
      simp [σ, h, abs_of_nonpos h']
  have hS : S = ∑ x, w x * φ x * g x := by
    calc
      S = ∑ i, σ i * b i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hσ i).symm
      _ = ∑ i, σ i * (∑ x, w x * a i x * φ x) := by
        rfl
      _ = ∑ x, w x * φ x * (∑ i, σ i * a i x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ x, w x * φ x * g x := by
        rfl
  have hinner : (∑ x, w x * g x * φ x) = S := by
    rw [hS]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hsquares : 0 ≤ ∑ x, w x * (g x - S * φ x) ^ 2 := by
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (hw x) (sq_nonneg _)
  have hsum_const_mul (r : ℝ) (f : κ → ℝ) :
      (∑ x, r * f x) = r * ∑ x, f x := by
    rw [Finset.mul_sum]
  have hexpand :
      (∑ x, w x * (g x - S * φ x) ^ 2) =
        (∑ x, w x * (g x) ^ 2) - 2 * S * S + S ^ 2 * (∑ x, w x * (φ x) ^ 2) := by
    calc
      (∑ x, w x * (g x - S * φ x) ^ 2) =
          ∑ x, (w x * (g x) ^ 2 -
            2 * S * (w x * g x * φ x) +
            S ^ 2 * (w x * (φ x) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (∑ x, w x * (g x) ^ 2) -
            (∑ x, 2 * S * (w x * g x * φ x)) +
            (∑ x, S ^ 2 * (w x * (φ x) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x, w x * (g x) ^ 2) -
            2 * S * (∑ x, w x * g x * φ x) +
            S ^ 2 * (∑ x, w x * (φ x) ^ 2) := by
        rw [hsum_const_mul, hsum_const_mul]
      _ = (∑ x, w x * (g x) ^ 2) - 2 * S * S + S ^ 2 * (∑ x, w x * (φ x) ^ 2) := by
        rw [hinner]
  have hCS : S ^ 2 ≤ ∑ x, w x * (g x) ^ 2 := by
    have h := hsquares
    rw [hexpand] at h
    nlinarith [mul_nonneg (sq_nonneg S) (sub_nonneg.2 hφ)]
  have hg_sq (x : κ) :
      g x ^ 2 =
        ∑ i, ∑ j, (σ i * σ j) * (a i x * a j x) := by
    dsimp [g]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hCexpand :
      (∑ x, w x * (g x) ^ 2) =
        ∑ i, ∑ j, σ i * σ j * c i j := by
    calc
      (∑ x, w x * (g x) ^ 2) =
          ∑ x, w x *
            (∑ i, ∑ j, (σ i * σ j) * (a i x * a j x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hg_sq x]
      _ = ∑ x, ∑ i, ∑ j,
            w x * ((σ i * σ j) * (a i x * a j x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ x,
            w x * ((σ i * σ j) * (a i x * a j x)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, σ i * σ j * c i j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [c]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  have habssigma (i : ι) : |σ i| = 1 := by
    by_cases h : 0 ≤ b i <;> simp [σ, h]
  have hterm (i j : ι) :
      σ i * σ j * c i j ≤ |c i j| := by
    calc
      σ i * σ j * c i j ≤ |σ i * σ j * c i j| :=
        le_abs_self _
      _ = |c i j| := by
        rw [abs_mul, abs_mul, habssigma i, habssigma j]
        norm_num
  have hCbound :
      (∑ x, w x * (g x) ^ 2) ≤ ∑ i, ∑ j, |c i j| := by
    rw [hCexpand]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hterm i j
  simpa [S, b, c] using le_trans hCS hCbound

end Finset
