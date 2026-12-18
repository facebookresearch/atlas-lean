/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Best approximation through a scaled isometry

Let `T : K → E` satisfy `⟪T u, T v⟫ = a ⟪u, v⟫` (`a > 0`) and let `T*` be its adjoint. Then
`T (a⁻¹ T* x)` is a best approximation of `x` from the range of `T`, with squared error
`‖x‖² - ‖T* x‖² / a`, and the error vanishes exactly when `x` lies in the range of `T`.

## Main declarations

* `LinearMap.best_approx_of_inner_map_map_eq_smul`
-/

@[expose] public section

namespace LinearMap

/-- In real inner product spaces, for `T` with `⟪T u, T v⟫ = a ⟪u, v⟫` (`a > 0`) and adjoint `T*`,
the vector `T (a⁻¹ T* x)` is a
closest point to `x` in the range of `T`, the squared distance is `‖x‖² - ‖T* x‖² / a`, and it is zero
iff `x` is in the range of `T`. -/
theorem best_approx_of_inner_map_map_eq_smul
    {E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (tensor : K →ₗ[ℝ] E) (contract : E →ₗ[ℝ] K)
    (a : ℝ) (ha : a > 0)
    (hscale : ∀ u v : K,
      inner ℝ (tensor u) (tensor v) = a * inner ℝ u v)
    (hadjoint : ∀ u : E, ∀ v : K,
      inner ℝ u (tensor v) = inner ℝ (contract u) v)
    (x : E) :
    (∀ y : K, ‖x - tensor (a⁻¹ • contract x)‖ ≤ ‖x - tensor y‖) ∧
      ‖x - tensor (a⁻¹ • contract x)‖ ^ 2 =
        ‖x‖ ^ 2 - ‖contract x‖ ^ 2 / a ∧
      (‖x - tensor (a⁻¹ • contract x)‖ ^ 2 = 0 ↔
        ∃ y : K, x = tensor y) := by
  let z : K := a⁻¹ • contract x
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hz (v : K) :
      inner ℝ z v = a⁻¹ * inner ℝ (contract x) v := by
    change inner ℝ (a⁻¹ • contract x) v =
      a⁻¹ * inner ℝ (contract x) v
    rw [inner_smul_left]
    simp
  have hortho (v : K) :
      inner ℝ (x - tensor z) (tensor v) = 0 := by
    rw [inner_sub_left, hadjoint x v, hscale z v, hz v]
    field_simp [ha0]
    ring
  have hdecomp (y : K) :
      x - tensor y = (x - tensor z) + tensor (z - y) := by
    rw [map_sub]
    abel
  have hortho' (v : K) :
      inner ℝ (tensor v) (x - tensor z) = 0 := by
    rw [real_inner_comm]
    exact hortho v
  have hpyth (y : K) :
      ‖x - tensor y‖ ^ 2 =
        ‖x - tensor z‖ ^ 2 + ‖tensor (z - y)‖ ^ 2 := by
    rw [hdecomp y]
    calc
      ‖(x - tensor z) + tensor (z - y)‖ ^ 2 =
          inner ℝ ((x - tensor z) + tensor (z - y))
            ((x - tensor z) + tensor (z - y)) :=
        (real_inner_self_eq_norm_sq _).symm
      _ =
          inner ℝ (x - tensor z) (x - tensor z) +
            inner ℝ (tensor (z - y)) (tensor (z - y)) := by
        simp only [inner_add_left, inner_add_right, hortho, hortho']
        ring
      _ = ‖x - tensor z‖ ^ 2 + ‖tensor (z - y)‖ ^ 2 := by
        simp only [real_inner_self_eq_norm_sq]
  have hmin :
      ∀ y : K, ‖x - tensor z‖ ≤ ‖x - tensor y‖ := by
    intro y
    have hs :
        ‖x - tensor z‖ ^ 2 ≤ ‖x - tensor y‖ ^ 2 := by
      rw [hpyth y]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg (x - tensor z), norm_nonneg (x - tensor y)]
  have hzself :
      inner ℝ z z =
        a⁻¹ * (a⁻¹ * inner ℝ (contract x) (contract x)) := by
    calc
      inner ℝ z z = a⁻¹ * inner ℝ (contract x) z := hz z
      _ = a⁻¹ * (a⁻¹ * inner ℝ (contract x) (contract x)) := by
        change a⁻¹ * inner ℝ (contract x) (a⁻¹ • contract x) =
          a⁻¹ * (a⁻¹ * inner ℝ (contract x) (contract x))
        rw [inner_smul_right]
  have htensor :
      ‖tensor z‖ ^ 2 = ‖contract x‖ ^ 2 / a := by
    calc
      ‖tensor z‖ ^ 2 = inner ℝ (tensor z) (tensor z) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = a * inner ℝ z z := hscale z z
      _ = a * (a⁻¹ * (a⁻¹ * inner ℝ (contract x) (contract x))) := by
        rw [hzself]
      _ = inner ℝ (contract x) (contract x) / a := by
        field_simp [ha0]
      _ = ‖contract x‖ ^ 2 / a := by
        rw [real_inner_self_eq_norm_sq]
  have hxsplit :
      ‖x‖ ^ 2 = ‖x - tensor z‖ ^ 2 + ‖tensor z‖ ^ 2 := by
    simpa using (hpyth (0 : K))
  have hformula :
      ‖x - tensor z‖ ^ 2 =
        ‖x‖ ^ 2 - ‖contract x‖ ^ 2 / a := by
    calc
      ‖x - tensor z‖ ^ 2 =
          ‖x‖ ^ 2 - ‖tensor z‖ ^ 2 := by
        linarith [hxsplit]
      _ = ‖x‖ ^ 2 - ‖contract x‖ ^ 2 / a := by
        rw [htensor]
  have hiff :
      (‖x - tensor z‖ ^ 2 = 0 ↔
        ∃ y : K, x = tensor y) := by
    constructor
    · intro h
      have hn : ‖x - tensor z‖ = 0 := by
        nlinarith [norm_nonneg (x - tensor z)]
      have hr : x - tensor z = 0 := norm_eq_zero.mp hn
      exact ⟨z, sub_eq_zero.mp hr⟩
    · rintro ⟨y, hy⟩
      have hry : ‖x - tensor y‖ = 0 := by
        rw [hy]
        simp
      have hm := hmin y
      rw [hry] at hm
      have hn : ‖x - tensor z‖ = 0 :=
        le_antisymm hm (norm_nonneg _)
      simp [hn]
  exact And.intro hmin (And.intro hformula hiff)

end LinearMap
