/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.PullCurvature
import Mathlib.Tactic.Linarith

/-!
# From a sectional lower bound to an inequality on all pairs

For independent directions use the positive Gram determinant in the
definition of sectional curvature. For dependent directions use the
coordinate formula, which vanishes in this case.
-/

namespace MathlibExt.Geometry.TorusCollapse

private theorem zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : SmoothMetric E) (x u : E) : G.curvature x u 0 0 = 0 := by
  simp [SmoothMetric.curvature]

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M}

local notation "d" => mfderiv I I

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

private theorem gram_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (hb : b ≠ 0) (ha : ∀ c : ℝ, c • b ≠ a) :
    0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 := by
  have hn := norm_ne_zero_iff.mpr hb
  have h (c : ℝ) : ‖b‖ • a ≠ c • b := by
    intro he
    apply ha (‖b‖⁻¹ * c)
    rw [mul_smul, ← he, inv_smul_smul₀ hn]
  have h₁ := inner_lt_norm_mul_iff_real.mpr (h ‖a‖)
  have h₂ : inner ℝ a (-b) < ‖a‖ * ‖-b‖ := by
    apply inner_lt_norm_mul_iff_real.mpr
    simpa only [norm_neg, smul_neg, neg_smul] using h (-‖a‖)
  rw [inner_neg_right, norm_neg] at h₂
  nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

/-- A sectional lower bound of minus one on a smooth Riemannian manifold
implies the coordinate curvature inequality for the pullback metric of
any smooth local diffeomorphism from a finite-dimensional real normed space. -/
public theorem lower_of_sectional {G : SmoothMetric V} (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (hk : Manifold.SectionalCurvatureGE I M (-1)) : G.LowerBound := by
  intro x u v
  by_cases hv : v = 0
  · subst v
    simp [zero_right]
  have hj := (hp.isInvertible_mfderiv (by simp) x).injective
  by_cases hu : ∃ c : ℝ, c • v = u
  · obtain ⟨c, rfl⟩ := hu
    have hz : G.curvature x (c • v) v v = 0 := by
      simp [SmoothMetric.curvature, smul_apply]
    rw [hz, map_zero, zero_apply]
    have hpos (w : V) : 0 ≤ G.g x w w := by
      rw [hg, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact neg_nonpos.mpr (mul_nonneg (hpos _) (hpos _))
  have hb : d p x v ≠ 0 := fun e => hv (hj (e.trans (map_zero _).symm))
  have ha (c : ℝ) : c • d p x v ≠ d p x u := by
    intro e
    apply hu
    exact ⟨c, hj ((map_smul (d p x) c v).trans e)⟩
  have h := hk (p x) (d p x u) (d p x v) (linearIndependent_fin2.mpr ⟨hb, ha⟩)
  rw [Manifold.sectionalCurvature, le_div_iff₀ (gram_pos hb ha)] at h
  rw [hg, hg, hg, push_curvature hp hg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  linarith only [h, sq_nonneg (inner ℝ (d p x u) (d p x v))]

end MathlibExt.Geometry.TorusCollapse
