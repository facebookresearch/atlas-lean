/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConnectionChartCurvature

open MathlibExt.AlgebraicGeometry SmoothHarmonicBundleGeometry HarmonicChernWeilFormulas
open KahlerClassGeometry
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {B : SmoothComplexBundle n M r} (C : SmoothConnection B)

-- Frame independence needs only the real manifold structure.
example (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i)
    (v : Fin (2 * 2) → Coordinates n) :
    chernWeilValue B C 2 (B.core.indexAt x) x v = chernWeilValue B C 2 i x v :=
  chernWeilValue_eq_of_mem C ⟨hx, B.core.mem_baseSet_at x⟩ _ _

-- In a base chart flatness forces pointwise vanishing of local curvature.
example (h : IsFlat B C) (i : Fin B.count) (a : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) a).target)
    (hi : (chartAt (Coordinates n) a).symm z ∈ B.core.baseSet i) (u v : Coordinates n) :
    localCurvature (chartConnectionMatrix B C.matrix i a) z u v = 0 := by
  rw [← curvatureValue_chart C hz hi]
  exact h i _ hi _ _
