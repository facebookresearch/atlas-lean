/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ProjectedSpeed

/-! # Speed of the projection of a constant curve -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [MetricSpace M] [ChartedSpace V M]
  {p : V → M} {G : SmoothMetric V}

local notation "d" => mfderiv I I

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

example (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v)) (x : V) (t : ℝ) :
    speed (V := V) (p ∘ (fun _ : ℝ => x)) t = 0 := by
  rw [← projected_speed hp hg (differentiableAt_const x)]
  simp [SmoothMetric.sq]

end MathlibExt.Geometry.TorusCollapse
