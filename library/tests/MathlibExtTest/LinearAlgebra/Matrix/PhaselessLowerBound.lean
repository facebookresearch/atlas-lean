/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PhaselessLowerBound

open MathlibExt.Analysis.InnerProductSpace.FiniteFrame WithLp
open scoped InnerProductSpace

namespace MathlibExtTest.LinearAlgebra.Matrix.PhaselessLowerBound

-- The coordinate basis spans the plane, but (1, 1) and (1, -1) have the same measurements and
-- are neither equal nor opposite, so the partition bound is zero.
example : let f := EuclideanSpace.basisFun (Fin 2) ℝ
    let μ (J : Finset (Fin 2)) := lowerFrameEigenvalue fun i : J ↦ f i
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty
      (fun J : Finset (Fin 2) ↦ μ J + μ Jᶜ)) = 0 := by
  intro f μ
  let x : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]
  have hsub : x - y ≠ 0 := by
    intro h; have H := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [x, y, PiLp.sub_apply] at H
  have hadd : x + y ≠ 0 := by
    intro h; have H := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x, y, PiLp.add_apply] at H
  let M (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 fun i ↦ |inner ℝ (f i) z|
  have he : M x = M y := by
    ext i
    change |inner ℝ (f i) x| = |inner ℝ (f i) y|
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]
    fin_cases i <;> norm_num [x,y]
  apply le_antisymm _ (Real.sqrt_nonneg _)
  apply (isLeast_magnitude_ratio (fun i ↦ f i)).2
  exact ⟨x, y, lt_min (norm_pos_iff.mpr hsub) (norm_pos_iff.mpr hadd),
    by change 0 = ‖M x - M y‖ / _; rw [he, sub_self, norm_zero, zero_div]⟩

-- In dimension one the scalar map x ↦ |2x| scales the distance modulo sign by exactly two.
-- In particular the formula, which here has only the empty/full partitions, gives 2, not 4.
example : let μ (J : Finset Unit) := lowerFrameEigenvalue fun _ : J ↦ (2 : ℝ)
    Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (fun J : Finset Unit ↦ μ J + μ Jᶜ)) = 2 := by
  intro μ
  let f : Unit → ℝ := fun _ ↦ 2
  obtain ⟨x, y, hd, he⟩ := (isLeast_magnitude_ratio f).1
  let M (z : ℝ) : EuclideanSpace ℝ Unit := toLp 2 fun i ↦ |inner ℝ (f i) z|
  let d := min ‖x - y‖ ‖x + y‖
  change 0 < d at hd
  have hdist : abs (|x| - |y|) = d := by
    dsimp only [d, Real.norm_eq_abs]
    grind [abs_eq_max_neg]
  have hs : (|x| - |y|)^2 = d^2 := by rw [← hdist, sq_abs]
  have hm : ‖M x - M y‖ ^ 2 = (2 * d)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [M, f, RCLike.inner_apply, abs_mul, PiLp.sub_apply]
    nlinarith [hs]
  have hnorm : ‖M x - M y‖ = 2 * d := by nlinarith [norm_nonneg (M x - M y), hd, hm]
  refine he.trans ?_
  change ‖M x - M y‖ / d = 2
  rw [hnorm, mul_div_cancel_right₀ _ hd.ne']

end MathlibExtTest.LinearAlgebra.Matrix.PhaselessLowerBound
