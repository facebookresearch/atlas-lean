/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.CoordinateLinking

/-! # Intersections of fillings: direction of parametrization and the ambient ball -/

open Metric WithLp CoordinateSphere Set

noncomputable section

namespace CoordinateLinkingTest

private abbrev I := closedBall (0 : ℝ) 1
private abbrev W := WithLp 2 (ℝ × ℝ)
private abbrev D := closedBall (0 : W) 1

private lemma square_le_one (x : I) : x.val ^ 2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp x.property
  rw [Real.norm_eq_abs, abs_le] at h
  nlinarith [(sub_nonneg.mpr h.2), mul_nonneg (sub_nonneg.mpr h.2) (by linarith : 0 ≤ 1 + x.val)]

-- Both arcs reverse their boundary parametrizations. The first is bowed, so the intersection
-- forced by the unparametrized theorem is (0,1/2), not the origin.
private def bowed : C(I, D) where
  toFun x := ⟨toLp 2 (-x.val, (1 - x.val ^ 2) / 2), mem_closedBall_zero_iff.mpr (by
    have h := prod_norm_sq_eq_of_L2 (toLp 2 (-x.val, (1 - x.val ^ 2) / 2))
    simp only [toLp_fst, toLp_snd, norm_neg, Real.norm_eq_abs, sq_abs] at h
    nlinarith [square_le_one x, sq_nonneg x.val,
      mul_nonneg (sq_nonneg x.val) (sub_nonneg.mpr (square_le_one x)),
      norm_nonneg (toLp 2 (-x.val, (1 - x.val ^ 2) / 2))])⟩
  continuous_toFun := by fun_prop

private def vertical : C(I, D) where
  toFun y := ⟨toLp 2 (0, -y.val), mem_closedBall_zero_iff.mpr (by
    have h := prod_norm_sq_eq_of_L2 (toLp 2 ((0 : ℝ), -y.val))
    simp only [toLp_fst, toLp_snd, norm_zero, norm_neg, Real.norm_eq_abs, sq_abs] at h
    nlinarith [square_le_one y, norm_nonneg (toLp 2 ((0 : ℝ), -y.val))])⟩
  continuous_toFun := by fun_prop

example : ∃ p ∈ range bowed ∩ range vertical, p.val = toLp 2 ((0 : ℝ), 1 / 2) := by
  have hf : Topology.IsEmbedding bowed := bowed.continuous.isClosedEmbedding (fun x y h =>
    Subtype.ext (neg_injective (congrArg (fun p : D => p.val.fst) h))) |>.isEmbedding
  have hg : Topology.IsEmbedding vertical := vertical.continuous.isClosedEmbedding (fun x y h =>
    Subtype.ext (neg_injective (congrArg (fun p : D => p.val.snd) h))) |>.isEmbedding
  have incl₁ : range (leftBoundary (E := ℝ) ℝ) ⊆ range bowed := by
    rintro _ ⟨x, rfl⟩
    have h : x.val ^ 2 = 1 := by
      have he := congrArg (fun t : ℝ => t ^ 2) (norm_eq_of_mem_sphere x)
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using he
    refine ⟨⟨-x.val, mem_closedBall_zero_iff.mpr (by simp [norm_eq_of_mem_sphere])⟩,
      Subtype.ext (ofLp_injective 2 (Prod.ext ?_ ?_))⟩
    · exact neg_neg _
    · change (1 - (-x.val) ^ 2) / 2 = 0
      nlinarith
  have incl₂ : range (rightBoundary (F := ℝ) ℝ) ⊆ range vertical := by
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨-y.val, mem_closedBall_zero_iff.mpr (by simp [norm_eq_of_mem_sphere])⟩,
      Subtype.ext (ofLp_injective 2 (Prod.ext rfl (neg_neg _)))⟩
  obtain ⟨p,hp⟩ := embedded_disks_intersect bowed vertical hf hg incl₁ incl₂
  refine ⟨p, hp, ?_⟩
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hp
  have hxy : -x.val = 0 := congrArg (fun q : D => q.val.fst) (hx.trans hy.symm)
  rw [← hx]
  change toLp 2 (-x.val, (1 - x.val ^ 2) / 2) = _
  simp [neg_eq_zero.mp hxy]

-- The ambient-ball restriction is essential. An exterior arc from (-1,0) to (1,0) goes
-- above the vertical diameter; these continuous arcs in the plane do not meet.
example :
    let f : C(I, W) := ⟨fun x => toLp 2 (x.val, 2 * (1 - x.val ^ 2)), by fun_prop⟩
    let g : C(I, W) := ⟨fun y => toLp 2 ((0 : ℝ), y.val), by fun_prop⟩
    (∀ x, ‖x.val‖ = 1 → f x = toLp 2 (x.val, 0)) ∧
      (∀ y, g y = toLp 2 ((0 : ℝ), y.val)) ∧ Disjoint (range f) (range g) := by
  intro f g
  refine ⟨fun x hx => ?_, fun _ => rfl, Set.disjoint_left.mpr ?_⟩
  · have e := congrArg (fun t : ℝ => t ^ 2) hx
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at e
    change toLp 2 (x.val, 2 * (1 - x.val ^ 2)) = _
    simp [e]
  · rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hx : (0 : ℝ) = x.val := congrArg WithLp.fst hy
    have he : y.val = 2 * (1 - x.val ^ 2) := congrArg WithLp.snd hy
    rw [← hx] at he
    nlinarith [square_le_one y, sq_nonneg (y.val - 2)]

end CoordinateLinkingTest
