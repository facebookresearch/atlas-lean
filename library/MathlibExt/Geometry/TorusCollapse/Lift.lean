/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Projection
public import MathlibExt.Geometry.TorusCollapse.SectionalBound

/-!
# Lifting distances on a Riemannian torus

If the fibers of a smooth local diffeomorphism are lattice orbits,
the pullback metric is periodic by the chain rule. For a surjection
onto a smooth Riemannian manifold with its Riemannian distance,
the minimum distance to a fiber equals the distance downstairs.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [MetricSpace M]

/-- A periodic metric with uniform bounds and coordinate curvature
lower bound, together with a projection identifying precisely the
lattice translates. From each lift the distance to each fiber is
attained and equals the projected distance. -/
public structure Lift (n : ℕ) (M : Type*) [MetricSpace M] where
  G : SmoothMetric E(n)
  B : ℝ
  bounds : G.Bounds B
  periodic : G.Periodic
  lower : G.LowerBound
  p : E(n) → M
  onto : Function.Surjective p
  fibers : ∀ x y, p x = p y ↔ ∃ k, x = y + shift k
  project : ∀ x y, dist (p x) (p y) ≤ G.distance x y
  attain : ∀ x m, ∃ y, p y = m ∧ G.distance x y = dist (p x) m

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I(" n ")" => modelWithCornersSelf ℝ E(n)

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [ChartedSpace E(n) M] [IsManifold I(n) ∞ M]
  [Bundle.RiemannianBundle (fun y : M => TangentSpace I(n) y)]
  [IsContMDiffRiemannianBundle I(n) ∞ E(n) (fun y : M => TangentSpace I(n) y)]
  {p : E(n) → M}

omit [IsManifold I(n) ∞ M]
  [IsContMDiffRiemannianBundle I(n) ∞ E(n) (fun y : M => TangentSpace I(n) y)] in
private theorem periodic_pull (hp : IsLocalDiffeomorph I(n) I(n) ∞ p)
    (he : ∀ x y, p x = p y ↔ ∃ k, x = y + shift k) {G : SmoothMetric E(n)}
    (hg : ∀ x u v, G.g x u v =
      inner ℝ (mfderiv I(n) I(n) p x u) (mfderiv I(n) I(n) p x v)) : G.Periodic := by
  intro x k
  ext u v
  let T := fun y : E(n) => y + shift k
  have ht : p ∘ T = p := funext fun y => (he _ _).mpr ⟨k, rfl⟩
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (shift k)
  have hT : MDifferentiableAt I(n) I(n) T x :=
    mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
  have h := congrArg (fun f : E(n) → M => inner ℝ (mfderiv I(n) I(n) f x u)
    (mfderiv I(n) I(n) f x v)) ht
  rw [mfderiv_comp x (hp.contMDiff.mdifferentiableAt (by simp)) hT, mfderiv_eq_fderiv,
    show fderiv ℝ T x = _ from hd.fderiv] at h
  rw [hg, hg]
  exact h

/-- A smooth local diffeomorphism from Euclidean space onto a smooth
Riemannian manifold carrying its Riemannian distance yields a lift if
its fibers are lattice orbits and sectional curvature is at least minus one. -/
public theorem has_lift [IsRiemannianManifold I(n) M]
    (hp : IsLocalDiffeomorph I(n) I(n) ∞ p) (hs : Function.Surjective p)
    (he : ∀ x y, p x = p y ↔ ∃ k, x = y + shift k)
    (hk : Manifold.SectionalCurvatureGE I(n) M (-1)) : Nonempty (Lift n M) := by
  obtain ⟨G, hg⟩ := pull_metric hp
  have hper := periodic_pull hp he hg
  obtain ⟨B, h⟩ := hper.bounds
  refine ⟨⟨G, B, h, hper, lower_of_sectional hp hg hk, p, hs, he,
    projection_le hp hg h, fun x m => ?_⟩⟩
  obtain ⟨f, hf, hd, ha⟩ := SmoothMetric.fiber_distance h hper hs he x
  have hq := hp.isOpenMap.isQuotientMap hp.contMDiff.continuous hs
  have hc : Continuous f := hq.continuous_iff.mpr (h.continuous_of_dominated (f := f ∘ p) hd)
  obtain ⟨y, hy, hxy⟩ := ha m
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · simpa [hf, hxy] using dominated_le_dist hp hg hs hc hd (p x) m
  · rw [← hy]
    exact projection_le hp hg h _ _

end MathlibExt.Geometry.TorusCollapse
