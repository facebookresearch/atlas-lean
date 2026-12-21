/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Image of the closed unit ball in singular coordinates

A finite singular value expansion identifies the image of the closed unit ball with a solid
ellipsoid inside the range of the map. Its semiaxis lengths are the positive singular values.
-/

@[expose] public section

namespace LinearMap

open Metric

/-- **Image of the closed unit ball in singular coordinates.** Let $T:E\to F$ have a finite
expansion $Tx=\sum_i s_i\langle e_i,x\rangle f_i$ between real inner product spaces, with
orthonormal families $(e_i)$ and $(f_i)$ and $s_i>0$. A vector $y$ is the image of a vector
of norm at most one if and only if $y$ belongs to the range of $T$ and
$\sum_i (\langle f_i,y\rangle/s_i)^2\leq 1$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §7F, 7.99 and its
proof, p. 288 (https://linear.axler.net/LADR4e.pdf#page=302), gives the ellipsoid and singular
coordinate test for the image of the open unit ball under an invertible operator. The closed-ball
criterion with an explicit range condition for a possibly singular map between different spaces,
assuming only a finite expansion, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §4.1. -/
theorem mem_image_closedUnitBall_iff_of_singular_expansion {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype ι] (T : E →ₗ[ℝ] F) {s : ι → ℝ} (hs : ∀ i, 0 < s i) {e : ι → E} {f : ι → F}
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hT : ∀ x, T x = ∑ i, (s i * inner ℝ (e i) x) • f i) (y : F) :
    y ∈ T '' closedBall 0 1 ↔ y ∈ T.range ∧ ∑ i, (inner ℝ (f i) y / s i) ^ 2 ≤ 1 := by
  have hcoord (x : E) (i : ι) : inner ℝ (f i) (T x) / s i = inner ℝ (e i) x := by
    rw [hT, hf.inner_right_fintype, mul_div_cancel_left₀ _ (hs i).ne']
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨T.mem_range_self x, ?_⟩
    simp_rw [hcoord]
    have hx1 := mem_closedBall_zero_iff.mp hx
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx1 2
    simpa only [Real.norm_eq_abs, sq_abs] using (he.sum_inner_products_le x).trans hx2
  · rintro ⟨⟨x, rfl⟩, hy⟩
    let c (i : ι) := inner ℝ (e i) x
    refine ⟨∑ i, c i • e i, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp_rw [hcoord] at hy
      have hsq : ‖∑ i, c i • e i‖ ^ 2 = ∑ i, (c i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, he.inner_sum]
        simp [sq]
      apply le_of_sq_le_sq _ zero_le_one
      simpa only [hsq, one_pow] using hy
    · rw [hT (∑ i, c i • e i), hT x]
      simp [he.inner_right_fintype, c]

end LinearMap
