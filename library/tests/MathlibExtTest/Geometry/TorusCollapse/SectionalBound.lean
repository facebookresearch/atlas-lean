/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.SectionalBound

/-! # A simultaneous metric and curvature bound in local coordinates -/

namespace MathlibExt.Geometry.TorusCollapse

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

example (hp : IsLocalDiffeomorph I I ∞ p) (hk : Manifold.SectionalCurvatureGE I M (-1)) :
    ∃ G : SmoothMetric V, G.LowerBound ∧
      ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v) := by
  obtain ⟨G, hg⟩ := pull_metric hp
  exact ⟨G, lower_of_sectional hp hg hk, hg⟩

end MathlibExt.Geometry.TorusCollapse
