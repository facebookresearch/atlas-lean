/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ContinuousTimeMirrorDescent
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Analysis.Convex.MirrorDescent

/-! ### The Euclidean regularizer -/

variable {N : ℕ}

/-- The Euclidean regularizer `Φ x = ‖x‖² / 2`. -/
noncomputable def halfSqNorm (x : EuclideanSpace ℝ (Fin N)) : ℝ := ‖x‖ ^ 2 / 2

lemma hasFDerivAt_halfSqNorm (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt halfSqNorm (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have e : (fun y : EuclideanSpace ℝ (Fin N) => (1 / 2 : ℝ) * ‖y‖ ^ 2) = halfSqNorm := by
    funext y
    simp only [halfSqNorm]
    ring
  rw [e] at h
  convert h using 1
  ext v
  simp

lemma fderiv_halfSqNorm : fderiv ℝ (halfSqNorm (N := N)) = fun x => innerSL ℝ x :=
  funext fun x => (hasFDerivAt_halfSqNorm x).fderiv

lemma differentiableAt_halfSqNorm (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ halfSqNorm x ∧ DifferentiableAt ℝ (fderiv ℝ halfSqNorm) x := by
  refine ⟨(hasFDerivAt_halfSqNorm x).differentiableAt, ?_⟩
  rw [fderiv_halfSqNorm]
  exact (innerSL ℝ).differentiableAt

-- The Hessian of the Euclidean regularizer is the identity.
lemma hessian_halfSqNorm (x : EuclideanSpace ℝ (Fin N)) :
    hessian halfSqNorm x = ContinuousLinearMap.id ℝ _ := by
  have h2 : fderiv ℝ (fderiv ℝ halfSqNorm) x = innerSL ℝ := by
    rw [fderiv_halfSqNorm]
    exact (innerSL ℝ).fderiv
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [hessian, InnerProductSpace.continuousLinearMapOfBilin_apply, h2]
  simp

-- Its Bregman divergence is half the squared distance, so it is `1`-strongly convex.
example (x y : EuclideanSpace ℝ (Fin N)) :
    bregman halfSqNorm (fderiv ℝ halfSqNorm) x y = ‖y - x‖ ^ 2 / 2 := by
  rw [fderiv_halfSqNorm]
  simp only [bregman, halfSqNorm, innerSL_apply_apply, @norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

-- A point outside `K` has an empty normal cone.
example (K : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) (hx : x ∉ K) :
    normalCone K x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hn => hx hn.1

-- At a point of the unit sphere, the outward normal `x` is in the normal cone of the closed unit
-- ball ...
example (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ = 1) :
    x ∈ normalCone (Metric.closedBall 0 1) x := by
  refine ⟨by simp [hx], fun y hy => ?_⟩
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  have h := real_inner_le_norm x y
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
  rw [hx] at h
  nlinarith

-- ... and the inward normal `-x` is not, as the center `0` of the ball shows.
example (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ = 1) :
    -x ∉ normalCone (Metric.closedBall 0 1) x := by
  rintro ⟨-, h⟩
  have h0 := h 0 (by simp)
  rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hx] at h0
  norm_num at h0

-- With zero cost, the constant curve at a point of `K` is continuous-time mirror descent for every
-- regularizer.
lemma isContinuousTimeMirrorDescent_const (K : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : x₀ ∈ K) :
    IsContinuousTimeMirrorDescent K Φ 0 (fun _ => x₀) x₀ := by
  refine ⟨rfl, fun _ _ => hx₀, fun T _ => ?_, Filter.Eventually.of_forall fun t =>
    ⟨0, hasDerivAt_const t x₀, hx₀, fun y _ => by simp⟩⟩
  exact (LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval

-- Without constraint and with the Euclidean regularizer, a constant cost `a` gives the straight
-- descent `x(t) = x₀ - t • a`, whose velocity is `-a`.
example (a x₀ : EuclideanSpace ℝ (Fin N)) :
    IsContinuousTimeMirrorDescent Set.univ halfSqNorm (fun _ => a) (fun t => x₀ - t • a) x₀ := by
  refine ⟨by simp, fun _ _ => Set.mem_univ _, fun T _ => ?_, Filter.Eventually.of_forall
    fun t => ⟨-a, ?_, Set.mem_univ _, fun y _ => ?_⟩⟩
  · exact ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  · simpa using ((hasDerivAt_id t).smul_const a).const_sub x₀
  · rw [hessian_halfSqNorm]
    simp

-- The hypotheses of `continuous_time_mirror_descent_exists_unique` hold together: on the closed
-- unit ball, with the Euclidean regularizer and zero cost, every solution stays at its initial
-- point.
example (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : ‖x₀‖ ≤ 1) (y : ℝ → EuclideanSpace ℝ (Fin N))
    (hy : IsContinuousTimeMirrorDescent (Metric.closedBall 0 1) halfSqNorm 0 y x₀) :
    ∀ t ≥ 0, y t = x₀ := by
  have hx₀K : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by simpa using hx₀
  obtain ⟨x, -, huniq⟩ := continuous_time_mirror_descent_exists_unique N (Metric.closedBall 0 1)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) halfSqNorm
    (fun x _ => differentiableAt_halfSqNorm x) 1 one_pos
    (fun x _ y _ => by
      rw [fderiv_halfSqNorm]
      simp only [bregman, halfSqNorm, innerSL_apply_apply, @norm_sub_sq_real, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm x y]
      linarith)
    (fun _ => ContinuousLinearMap.id ℝ _)
    (fun x _ => by simp [hessian_halfSqNorm]) continuousOn_const 0 continuousOn_const x₀ hx₀K
  have hL : ∃ L : ℝ≥0, LipschitzOnWith L (hessian halfSqNorm) (Metric.closedBall 0 1) :=
    ⟨0, by
      have : hessian (halfSqNorm (N := N)) = fun _ => ContinuousLinearMap.id ℝ _ :=
        funext hessian_halfSqNorm
      rw [this]
      exact (LipschitzWith.const _).lipschitzOnWith⟩
  have hc : LocallyLipschitzOn (Set.Ici 0) (0 : ℝ → EuclideanSpace ℝ (Fin N)) :=
    (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin N))).locallyLipschitz.locallyLipschitzOn
  intro t ht
  rw [huniq hL hc y hy ht,
    ← huniq hL hc _ (isContinuousTimeMirrorDescent_const _ _ x₀ hx₀K) ht]

/-! ### A regularizer with singular Hessian on a set with empty interior -/

/-- The first coordinate functional of `ℝ²`. -/
noncomputable abbrev fst₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The regularizer `Φ x = (x 0)² / 2` on `ℝ²`, which ignores the coordinate `x 1`. -/
noncomputable def halfSqFst (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 / 2

lemma hasFDerivAt_halfSqFst (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt halfSqFst (fst₂.smulRight fst₂ x) x := by
  have h := ((fst₂.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
  have e : (fun y : EuclideanSpace ℝ (Fin 2) => (1 / 2 : ℝ) * (fst₂ y) ^ 2) = halfSqFst := by
    funext y
    simp only [halfSqFst, fst₂, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  rw [e] at h
  convert h using 1
  ext v
  simp [fst₂]
  ring

lemma fderiv_halfSqFst : fderiv ℝ halfSqFst = fst₂.smulRight fst₂ :=
  funext fun x => (hasFDerivAt_halfSqFst x).fderiv

lemma differentiableAt_halfSqFst (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ halfSqFst x ∧ DifferentiableAt ℝ (fderiv ℝ halfSqFst) x := by
  refine ⟨(hasFDerivAt_halfSqFst x).differentiableAt, ?_⟩
  rw [fderiv_halfSqFst]
  exact ContinuousLinearMap.differentiableAt _

lemma hessian_halfSqFst (x v : EuclideanSpace ℝ (Fin 2)) :
    hessian halfSqFst x v = v 0 • EuclideanSpace.single 0 1 := by
  have h2 : fderiv ℝ (fderiv ℝ halfSqFst) x = fst₂.smulRight fst₂ := by
    rw [fderiv_halfSqFst]
    exact ContinuousLinearMap.fderiv _
  refine ext_inner_right ℝ fun w => ?_
  rw [hessian, InnerProductSpace.continuousLinearMapOfBilin_apply, h2, real_inner_smul_left,
    EuclideanSpace.inner_single_left, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  simp [fst₂]

-- Its Hessian is singular: it kills the second basis vector.
example (x : EuclideanSpace ℝ (Fin 2)) :
    hessian halfSqFst x (EuclideanSpace.single 1 1) = 0 := by
  simp [hessian_halfSqFst]

-- So no operator is a left inverse of it, and the inverse-Hessian hypothesis of
-- `continuous_time_mirror_descent_exists_unique` fails.
example (x : EuclideanSpace ℝ (Fin 2))
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    H.comp (hessian halfSqFst x) ≠ ContinuousLinearMap.id ℝ _ := by
  intro h
  have h1 := congrArg (fun T => T (EuclideanSpace.single 1 1) 1) h
  simp [hessian_halfSqFst] at h1

/-- The segment from `0` to the first basis vector of `ℝ²`, a compact convex set with empty
interior. -/
noncomputable abbrev seg₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ 0 (EuclideanSpace.single 0 1)

lemma snd_eq_zero_of_mem_seg₂ {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seg₂) : x 1 = 0 := by
  obtain ⟨a, b, -, -, -, rfl⟩ := hx
  simp

lemma isCompact_seg₂ : IsCompact seg₂ := by
  rw [seg₂, segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

-- On the segment, `halfSqFst` is `1`-strongly convex in the Bregman form.
lemma halfSqFst_strong {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seg₂) (hy : y ∈ seg₂) :
    1 / 2 * ‖y - x‖ ^ 2 ≤ bregman halfSqFst (fderiv ℝ halfSqFst) x y := by
  rw [fderiv_halfSqFst, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [bregman, halfSqFst, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    fst₂, EuclideanSpace.proj, PiLp.proj_apply, PiLp.sub_apply, snd_eq_zero_of_mem_seg₂ hx,
    snd_eq_zero_of_mem_seg₂ hy]
  nlinarith [sq_nonneg (y 0 - x 0)]

-- The general theorems need no inverse Hessian: on the segment, continuous-time mirror descent for
-- `halfSqFst` exists from `0` for every continuous cost, and it is unique.
example (c : ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ContinuousOn c (Set.Ici 0)) :
    ∃ x, IsContinuousTimeMirrorDescent seg₂ halfSqFst c x 0 ∧
      ∀ y, IsContinuousTimeMirrorDescent seg₂ halfSqFst c y 0 → Set.EqOn x y (Set.Ici 0) := by
  have hK : Convex ℝ seg₂ := convex_segment _ _
  have hL : LipschitzOnWith 0 (hessian halfSqFst) seg₂ := by
    have : hessian halfSqFst = fun _ => hessian halfSqFst 0 := by
      funext x
      ext1 v
      simp [hessian_halfSqFst]
    rw [this]
    exact (LipschitzWith.const _).lipschitzOnWith
  obtain ⟨x, hx⟩ := exists_isContinuousTimeMirrorDescent isCompact_seg₂ hK
    (fun x _ => differentiableAt_halfSqFst x) one_pos (fun _ hx _ hy => halfSqFst_strong hx hy)
    hc (left_mem_segment ℝ _ _)
  exact ⟨x, hx, fun y hy => hx.eqOn isCompact_seg₂ hK (fun x _ => differentiableAt_halfSqFst x)
    one_pos (fun _ hx _ hy => halfSqFst_strong hx hy) hL hc hy⟩

end MathlibExt.Analysis.Convex.MirrorDescent
