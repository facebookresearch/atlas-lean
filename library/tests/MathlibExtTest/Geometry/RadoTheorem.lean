/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RadoTheorem

/-!
# Tests for Radó's theorem

The preferred charts of a connected Hausdorff Riemann surface have a countable subcover.
-/

open Set TopologicalSpace
open MathlibExt.Geometry.RadoTheoremWanted.Geometry

namespace MathlibExtTest.Geometry.RadoTheorem

example {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] :
    ∃ S : Set X, S.Countable ∧ ⋃ x ∈ S, (chartAt ℂ x).source = univ := by
  let : SecondCountableTopology X := rado_riemannSurface
  exact TopologicalSpace.countable_cover_nhds fun x ↦
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)

end MathlibExtTest.Geometry.RadoTheorem
