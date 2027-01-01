/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.LocalCoordinates
public import MathlibExt.Geometry.TorusCollapse.CoordinateFields
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# The Levi-Civita connection in local coordinates

For a smooth local diffeomorphism from a finite-dimensional normed space,
compare the two Koszul identities one pairing at a time. The comparison
uses only smoothness of the fields at the point of evaluation.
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

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

variable {G : SmoothMetric V}

omit [FiniteDimensional ℝ V] [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)] in
private theorem pull_pair (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (A B : (y : M) → TangentSpace I y) (x : V) :
    G.g x (pb p A x) (pb p B x) = inner ℝ (A (p x)) (B (p x)) := by
  erw [hg, push_pull hp, push_pull hp]

private theorem pull_derivative (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (A : (y : M) → TangentSpace I y)
    (hb : ContDiffAt ℝ ∞ (pb p B) x) (hc : ContDiffAt ℝ ∞ (pb p C) x) :
    fderiv ℝ (fun y => G.g y (pb p B y) (pb p C y)) x (pb p A x) =
      mvfderiv I (fun y => inner ℝ (B y) (C y)) (p x) (A (p x)) := by
  have h := ContMDiffAt.inner_bundle (E := fun y : M => TangentSpace I y) (b := id)
    (v := B) (w := C) ((smooth_pullback_iff hp).mp hb) ((smooth_pullback_iff hp).mp hc)
  have h' := mvfderiv_comp_apply x (h.mdifferentiableAt (by simp))
    ((hp.contMDiff x).mdifferentiableAt (by simp)) (pb p A x)
  rw [mvfderiv_eq_fderiv, push_pull hp] at h'
  simp only [pull_pair hp hg]
  exact h'

private theorem connection_inner (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (ha : ContDiffAt ℝ ∞ (pb p A) x)
    (hb : ContDiffAt ℝ ∞ (pb p B) x) (hc : ContDiffAt ℝ ∞ (pb p C) x) :
    inner ℝ (d p x (G.connection (pb p A) (pb p B) x)) (C (p x)) =
      inner ℝ (lc B (p x) (A (p x))) (C (p x)) := by
  have h := CovariantDerivative.leviCivitaConnection_apply_inner I
    (((smooth_pullback_iff hp).mp ha).mdifferentiableAt (by simp))
    (((smooth_pullback_iff hp).mp hb).mdifferentiableAt (by simp))
    (((smooth_pullback_iff hp).mp hc).mdifferentiableAt (by simp))
  erw [← push_pull hp C x, ← hg, G.koszul ha hb hc, pull_derivative hp hg A hb hc,
    pull_derivative hp hg B hc ha, pull_derivative hp hg C ha hb,
    ← pull_bracket hp ha hc, ← pull_bracket hp hb ha, ← pull_bracket hp hc hb,
    pull_pair hp hg, pull_pair hp hg, pull_pair hp hg, push_pull hp]
  exact h.symm

/-- For a smooth local diffeomorphism from a finite-dimensional real normed
space with the pullback metric, the differential carries the coordinate
connection of two pulled-back fields to the Levi-Civita derivative at the
image point, assuming both pullbacks are smooth at the point. -/
public theorem push_connection (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (ha : ContDiffAt ℝ ∞ (pb p A) x)
    (hb : ContDiffAt ℝ ∞ (pb p B) x) :
    d p x (G.connection (pb p A) (pb p B) x) = lc B (p x) (A (p x)) := by
  apply ext_inner_right ℝ
  intro w
  have h := connection_inner hp hg ha hb (C := FiberBundle.extend V w)
    ((smooth_pullback_iff hp).mpr (FiberBundle.contMDiffAt_extend I V w))
  rwa [FiberBundle.extend_apply_self] at h

end MathlibExt.Geometry.TorusCollapse
