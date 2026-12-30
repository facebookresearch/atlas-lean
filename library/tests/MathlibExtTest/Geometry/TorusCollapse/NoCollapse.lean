/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.NoCollapse

/-! # The noncollapse theorem specializes to dimension two and the unit interval -/

namespace MathlibExt.Geometry.ToriCannotCollapseToIntervalAIMTopologyProblem232Wanted

example : toriCannotCollapseToInterval := toriCannotCollapseToInterval_holds

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "I" => modelWithCornersSelf ℝ V
local notation "∞" => ((⊤ : ENat) : WithTop ENat)

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

example (M : ℕ → Type) [∀ i, MetricSpace (M i)] [∀ i, CompactSpace (M i)]
    [∀ i, Nonempty (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold I ∞ (M i)]
    [∀ i, Bundle.RiemannianBundle (fun x : M i ↦ TangentSpace I x)]
    [∀ i, IsContMDiffRiemannianBundle I ∞ V (fun x : M i ↦ TangentSpace I x)]
    [∀ i, IsRiemannianManifold I (M i)] (ht : ∀ i, IsStandardTorus 2 (M i))
    (hk : ∀ i, Manifold.SectionalCurvatureGE I (M i) (-1)) :
    ¬ Filter.Tendsto (fun i ↦ GromovHausdorff.ghDist (M i) (Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds 0) :=
  toriCannotCollapseToInterval_holds 2 1 zero_lt_one M ht hk

end MathlibExt.Geometry.ToriCannotCollapseToIntervalAIMTopologyProblem232Wanted
