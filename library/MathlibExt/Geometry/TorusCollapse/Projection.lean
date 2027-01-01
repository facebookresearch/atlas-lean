/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.DeckDistance
public import MathlibExt.Geometry.TorusCollapse.ProjectedSpeed
import Mathlib.Tactic.Linarith

/-!
# Comparing lifted and Riemannian distances

For a smooth local diffeomorphism with uniformly bounded pullback
metric from a finite-dimensional real normed space, a
minimizing segment projects to a curve of the same length. For a
surjection, the increase of a continuous function dominated after
pullback by lifted distance is bounded along each continuously
differentiable path by its length. Use local inverses for this bound.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M} {G : SmoothMetric V}

local notation "d" => mfderiv I I
local notation "J" => modelWithCornersSelf ℝ ℝ

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsRiemannianManifold (modelWithCornersSelf ℝ V) M]

/-- A smooth local diffeomorphism from a finite-dimensional real normed
space with uniformly bounded pullback metric to a smooth Riemannian
manifold carrying its Riemannian distance does not increase distances. -/
public theorem projection_le (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    {B : ℝ} (h : G.Bounds B) (x y : V) : dist (p x) (p y) ≤ G.distance x y := by
  obtain ⟨X, hx⟩ := h.segment x y
  have hc : ContMDiff J I 1 (p ∘ X) :=
    (hp.contMDiff.of_le (by simp)).comp (contMDiff_iff_contDiff.mpr (hx.smooth.of_le (by simp)))
  have he := Manifold.riemannianEDist_le_pathELength hc.contMDiffOn
    (show (p ∘ X) 0 = p x by simp [hx.start])
    (show (p ∘ X) 1 = p y by simp [hx.finish]) zero_le_one
  have hs : (∫ t in (0 : ℝ)..1, speed (V := V) (p ∘ X) t) =
      ∫ _ in (0 : ℝ)..1, G.distance x y := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact (projected_speed hp hg (hx.smooth.differentiable (by simp) t)).symm.trans
      (by rw [hx.speed t ht, Real.sqrt_sq (G.distance_nonneg _ _)])
  rw [← IsRiemannianManifold.out, path_length hc, hs,
    intervalIntegral.integral_const, sub_zero, one_smul, edist_dist] at he
  exact (ENNReal.ofReal_le_ofReal_iff (G.distance_nonneg x y)).mp he

omit [FiniteDimensional ℝ V] in
/-- Suppose a smooth local diffeomorphism onto a smooth Riemannian
manifold carrying its Riemannian distance induces the given metric on
a real normed space. If the increase of a continuous real function
after pullback is bounded by lifted distance, then the increase on
the manifold is bounded by Riemannian distance. -/
public theorem dominated_le_dist (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (hs : Function.Surjective p) {f : M → ℝ} (hf : Continuous f)
    (hd : ∀ x y, f (p y) - f (p x) ≤ G.distance x y) (a b : M) :
    f b - f a ≤ dist a b := by
  by_contra! h
  have he : Manifold.riemannianEDist I a b < ENNReal.ofReal (f b - f a) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr h
  obtain ⟨γ, h₀, h₁, hc, hl, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt he zero_lt_one
  rw [path_length hc] at hl
  apply hl.not_ge
  apply ENNReal.ofReal_le_ofReal
  have h' : (f ∘ γ) 1 - (f ∘ γ) 0 ≤ ∫ t in (0 : ℝ)..1, speed (V := V) γ t := by
    refine G.increase_le_integral zero_le_one (hf.comp hc.continuous).continuousOn
      (continuous_speed hc) (fun t _ => ?_)
    obtain ⟨x, hx⟩ := hs (γ t)
    obtain ⟨X, hX, hdX, hv, ht⟩ := local_lift hp hg hc t hx.symm
    refine ⟨X, deriv X t, hdX.hasDerivAt, hv, ht.mono fun s he' => ?_⟩
    change f (γ s) - f (γ t) ≤ _
    rw [← he', ← ht.eq_of_nhds]
    exact hd _ _
  simpa [h₀, h₁] using h'

end MathlibExt.Geometry.TorusCollapse
