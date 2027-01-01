/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.PullCurvature

/-! # Vanishing of the image of curvature on a repeated direction -/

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

example {G : SmoothMetric V} (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v)) (x u w : V) :
    Manifold.riemannCurvature I (p x) (d p x u) (d p x u) (d p x w) = 0 := by
  erw [← push_curvature hp hg]
  simp [SmoothMetric.curvature]
  exact map_zero (d p x)

end MathlibExt.Geometry.TorusCollapse
