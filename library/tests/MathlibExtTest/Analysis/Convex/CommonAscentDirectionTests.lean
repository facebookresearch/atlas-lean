/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.CommonAscentDirection

/-!
# A common lower bound on the change in each objective after one step: tests

* Two linear objectives in the plane with gradients `(1, 0)` and `(-2, 1)`: a step of size `1`
  along the point of least norm raises both by `1/10`, at least the guaranteed `1/10` (with
  `L = 0`) and `1/20` (with `L = 1`), while the step along the mean lowers the first by `1/2`.
* Two opposite vectors: the point of least norm is `0` and no direction raises both.
* One vector: the point of least norm is the vector itself.
-/

public section

namespace MathlibExtTest.Analysis.Convex.CommonAscentDirectionTests

open MathlibExt.Analysis.Convex.CommonAscentDirection
open scoped RealInnerProductSpace

-- The two gradients `(1, 0)` and `(-2, 1)`.
private noncomputable def g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[-2, 1]]

-- The two linear objectives with these gradients.
private noncomputable def f (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪g i, x⟫

-- The quadratic lower bound holds with every `L ≥ 0`, the objectives being linear.
private theorem f_bound {L : ℝ} (hL : 0 ≤ L) (i : Fin 2) (x u : EuclideanSpace ℝ (Fin 2)) :
    f i x + ⟪g i, u⟫ - L / 2 * ‖u‖ ^ 2 ≤ f i (x + u) := by
  simp only [f, inner_add_right]
  nlinarith [sq_nonneg ‖u‖]

-- The point of least norm and the two steps.
example : minNormCombination g = !₂[1 / 10, 3 / 10] ∧
    (∀ i, f i (minNormCombination g) = 1 / 10) ∧
    (∀ i, f i 0 + 1 * (1 - 0 * 1 / 2) * ‖minNormCombination g‖ ^ 2 ≤
      f i (0 + (1 : ℝ) • minNormCombination g)) ∧
    (∀ i, f i 0 + ‖minNormCombination g‖ ^ 2 / (2 * 1) ≤
      f i (0 + (1 : ℝ)⁻¹ • minNormCombination g)) ∧
    f 0 ((1 / 2 : ℝ) • (g 0 + g 1)) = -1 / 2 := by
  obtain ⟨hmean, hd, hinner⟩ := minNormCombination_example
  refine ⟨hd, fun i ↦ hinner i, fun i ↦ ?_, fun i ↦ ?_, hmean⟩
  · exact (le_apply_add_smul_minNormCombination g f 0 0
      fun i u ↦ f_bound le_rfl i 0 u).1 1 zero_le_one i
  · exact (le_apply_add_smul_minNormCombination g f 0 1
      fun i u ↦ f_bound zero_le_one i 0 u).2 one_pos i

-- Two opposite vectors: the point of least norm is `0` and no direction raises both.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : H) :
    minNormCombination ![v, -v] = 0 ∧ ¬ ∃ u : H, ∀ i, 0 < ⟪![v, -v] i, u⟫ := by
  have h0 : (0 : H) ∈ convexHull ℝ (Set.range ![v, -v]) := by
    have hv : v ∈ convexHull ℝ (Set.range ![v, -v]) := subset_convexHull ℝ _ ⟨0, rfl⟩
    have hw : -v ∈ convexHull ℝ (Set.range ![v, -v]) := subset_convexHull ℝ _ ⟨1, rfl⟩
    have h := convex_convexHull ℝ _ hv hw (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [smul_neg, add_neg_cancel] at h
  obtain ⟨-, -, h3, h4⟩ := inf_inner_le_norm_minNormCombination ![v, -v]
  have hd : minNormCombination ![v, -v] = 0 := h4.2 h0
  exact ⟨hd, fun h ↦ h3.1 h hd⟩

-- One vector: the point of least norm is the vector itself.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : H) :
    minNormCombination (fun _ : Fin 1 ↦ v) = v := by
  refine ((minNormCombination_spec (fun _ : Fin 1 ↦ v)).2.2.2.2.1 v
    (subset_convexHull ℝ _ ⟨0, rfl⟩) fun _ ↦ ?_).symm
  rw [real_inner_self_eq_norm_sq]

end MathlibExtTest.Analysis.Convex.CommonAscentDirectionTests
