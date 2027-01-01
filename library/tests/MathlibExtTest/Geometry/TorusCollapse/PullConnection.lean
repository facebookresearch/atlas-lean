/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.PullConnection

/-! # The pulled-back connection vanishes in a direction that is zero at the point -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M} {x : V} {A B : (y : M) → TangentSpace (modelWithCornersSelf ℝ V) y}

local notation "pb" => VectorField.mpullback I I
local notation "d" => mfderiv I I

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

example {G : SmoothMetric V} (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v))
    (ha : ContDiffAt ℝ ∞ (pb p A) x) (hb : ContDiffAt ℝ ∞ (pb p B) x)
    (hz : A (p x) = 0) : G.connection (pb p A) (pb p B) x = 0 := by
  apply (hp.isInvertible_mfderiv (by simp) x).injective
  erw [push_connection hp hg ha hb, hz, map_zero, map_zero]

end MathlibExt.Geometry.TorusCollapse
