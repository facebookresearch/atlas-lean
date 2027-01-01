/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Christoffel
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# A metric and fields in local coordinates

For a smooth local diffeomorphism from a finite-dimensional real normed
space, pull the metric back to bilinear forms on the fixed model space.
Smoothness of a vector field can be tested after this pullback, using
the inverse near the point in question.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M} {x : V} {A B : (y : M) → TangentSpace (modelWithCornersSelf ℝ V) y}

local notation "pb" => VectorField.mpullback I I
local notation "d" => mfderiv I I

/-- A field is smooth at the image point of a smooth local diffeomorphism
from a finite-dimensional real normed space to a smooth manifold if and
only if its pullback is smooth at the given point of the domain. -/
public theorem smooth_pullback_iff (hp : IsLocalDiffeomorph I I ∞ p) :
    ContDiffAt ℝ ∞ (pb p A) x ↔
      ContMDiffAt I (I).tangent ∞ (fun y => (⟨y, A y⟩ : TangentBundle I M)) (p x) := by
  let := FiniteDimensional.completeSpace ℝ V
  have h := hp.isInvertible_mfderiv (by simp)
  rw [← contMDiffAt_vectorSpace_iff_contDiffAt]
  refine ⟨fun ha => ?_, fun ha => ha.mpullback_vectorField_preimage
    (hp.contMDiff x) (h x) (by simp)⟩
  have ht := (hp.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x ha
  let e := hp x
  have hl := e.localInverse_eventuallyEq_left.eq_of_nhds
  refine (ht.comp_of_eq e.contMDiffAt_localInverse hl).congr_of_eventuallyEq ?_
  refine e.localInverse_eventuallyEq_right.mono fun y hy => ?_
  let z := e.localInverse y
  change (⟨y, A y⟩ : TangentBundle I M) = ⟨p z, d p z ((d p z).inverse (A (p z)))⟩
  rw [(h z).self_apply_inverse, show p z = y from hy]

omit [FiniteDimensional ℝ V] [IsManifold (modelWithCornersSelf ℝ V) ∞ M] in
/-- Along a smooth local diffeomorphism from a real
normed space, the differential carries every pulled-back vector back
to the original vector at the image point. -/
public theorem push_pull (hp : IsLocalDiffeomorph I I ∞ p) (A : (y : M) → TangentSpace I y)
    (x : V) : d p x (pb p A x) = A (p x) :=
  (hp.isInvertible_mfderiv (by simp) x).self_apply_inverse _

/-- The local coordinate expression for the Lie bracket of two fields
smooth at the image point of a smooth local diffeomorphism from a
finite-dimensional real normed space, by `VectorField.mpullback_mlieBracket`. -/
public theorem pull_bracket (hp : IsLocalDiffeomorph I I ∞ p)
    (ha : ContDiffAt ℝ ∞ (pb p A) x) (hb : ContDiffAt ℝ ∞ (pb p B) x) :
    pb p (VectorField.mlieBracket I A B) x =
      fderiv ℝ (pb p B) x (pb p A x) - fderiv ℝ (pb p A) x (pb p B x) := by
  let := FiniteDimensional.completeSpace ℝ V
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have ha' := ((smooth_pullback_iff hp).mp ha).mdifferentiableAt (by simp)
  have hb' := ((smooth_pullback_iff hp).mp hb).mdifferentiableAt (by simp)
  rw [VectorField.mpullback_mlieBracket ha' hb' (hp.contMDiff x) (by simp),
    ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  erw [VectorField.lieBracketWithin_univ]
  rfl

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

/-- The pullback of the Riemannian metric by a smooth local diffeomorphism
from a finite-dimensional real normed space to a smooth Riemannian manifold
admits smooth symmetric compatible coefficients. -/
public theorem pull_metric (hp : IsLocalDiffeomorph I I ∞ p) :
    ∃ G : SmoothMetric V, ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v) := by
  let g : V → V →L[ℝ] V →L[ℝ] ℝ := fun x =>
    (innerSL ℝ (E := TangentSpace I (p x))).bilinearComp (d p x) (d p x)
  have hv (u : V) : ContMDiff I (I).tangent ∞
      (fun x => (⟨p x, d p x u⟩ : TangentBundle I M)) :=
    (hp.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : V => u)).mpr contDiff_const)
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
    exact contMDiff_iff_contDiff.mp fun x =>
      ContMDiffAt.inner_bundle (E := fun y : M => TangentSpace I y) (b := p)
        (v := fun x => d p x u) (w := fun x => d p x v) (hv u x) (hv v x)
  have hs (x u v : V) : g x u v = g x v u := real_inner_comm (d p x v) (d p x u)
  have hpos (x u : V) (hu : u ≠ 0) : 0 < g x u u := by
    have h : d p x u ≠ 0 :=
      fun e => hu ((hp.isInvertible_mfderiv (by simp) x).injective (e.trans (map_zero _).symm))
    exact (real_inner_self_pos.mpr h)
  obtain ⟨G, hG⟩ := exists_metric hg hs hpos
  exact ⟨G, fun x u v => by rw [hG]; rfl⟩

end MathlibExt.Geometry.TorusCollapse
