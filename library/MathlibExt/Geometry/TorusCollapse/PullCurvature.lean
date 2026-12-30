/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.PullConnection
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature

/-!
# Curvature in local coordinates

Use the very extensions in the definition of Riemann curvature.
They are smooth near the base point, so the inner covariant derivative
agrees there with the smooth coordinate expression. This permits
differentiating the identity once more.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M} {x : V} {A B C : (y : M) → TangentSpace (modelWithCornersSelf ℝ V) y}

local notation "pb" => VectorField.mpullback I I
local notation "d" => mfderiv I I
local notation "lc" => CovariantDerivative.leviCivitaConnection I M

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

private theorem smooth_near (hp : IsLocalDiffeomorph I I ∞ p) (u : TangentSpace I (p x)) :
    ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (pb p (FiberBundle.extend V u)) y := by
  obtain ⟨s, hs, h⟩ := FiberBundle.exists_contMDiffOn_extend I V (k := ∞) u
  have h' : ∀ᶠ z in nhds (p x), s ∈ nhds z := eventually_mem_nhds_iff.mpr hs
  exact (hp.contMDiff.continuous.continuousAt.eventually h').mono fun y hy =>
    (smooth_pullback_iff hp).mpr (h.contMDiffAt hy)

omit [FiniteDimensional ℝ V] in
private theorem pull_extend (hp : IsLocalDiffeomorph I I ∞ p) (x u : V) :
    pb p (FiberBundle.extend V (d p x u)) x = u := by
  apply (hp.isInvertible_mfderiv (by simp) x).injective
  rw [push_pull hp, FiberBundle.extend_apply_self]

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

variable {G : SmoothMetric V}

private theorem push_direction (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (hb : ContDiffAt ℝ ∞ (pb p B) x) (D : V → V) :
    d p x (G.connection D (pb p B) x) = lc B (p x) (d p x (D x)) := by
  have h := push_connection hp hg (smooth_near hp (d p x (D x))).self_of_nhds hb
  erw [SmoothMetric.connection, pull_extend hp, FiberBundle.extend_apply_self] at h
  exact h

private theorem push_iterated (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (hb : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (pb p B) y)
    (hc : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (pb p C) y) (D : V → V) :
    d p x (G.connection D (G.connection (pb p B) (pb p C)) x) =
      lc (fun y => lc C y (B y)) (p x) (d p x (D x)) := by
  let F : (y : M) → TangentSpace I y := fun y => lc C y (B y)
  have he : Filter.EventuallyEq (nhds x) (pb p F) (G.connection (pb p B) (pb p C)) := by
    refine (hb.and hc).mono fun y hy => ?_
    apply (hp.isInvertible_mfderiv (by simp) y).injective
    rw [push_pull hp, push_connection hp hg hy.1 hy.2]
  have hs := G.smooth_connection hb.self_of_nhds hc.self_of_nhds
  have h := push_direction hp hg (hs.congr_of_eventuallyEq he) D
  erw [SmoothMetric.connection, he.fderiv_eq, he.eq_of_nhds] at h
  exact h

/-- The differential of a smooth local diffeomorphism from a finite-dimensional
real normed space with the pullback metric carries the coordinate curvature
to the Riemann curvature defined using `CovariantDerivative.extendCurvature`. -/
public theorem push_curvature (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v)) (x u v w : V) :
    d p x (G.curvature x u v w) =
      Manifold.riemannCurvature I (p x) (d p x u) (d p x v) (d p x w) := by
  have ha := smooth_near hp (d p x u)
  have hb := smooth_near hp (d p x v)
  have hc := smooth_near hp (d p x w)
  have he := G.connection_commutator ha.self_of_nhds hb.self_of_nhds hc.self_of_nhds
  have h := congrArg (d p x) he
  erw [map_sub, map_sub, push_iterated hp hg hb hc, push_iterated hp hg ha hc,
    push_direction hp hg hc.self_of_nhds, ← pull_bracket hp ha.self_of_nhds hb.self_of_nhds,
    push_pull hp, push_pull hp, push_pull hp, FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self, pull_extend hp, pull_extend hp, pull_extend hp] at h
  exact h.symm

end MathlibExt.Geometry.TorusCollapse
