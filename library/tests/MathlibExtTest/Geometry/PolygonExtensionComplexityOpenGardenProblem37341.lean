/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PolygonExtensionComplexityOpenGardenProblem37341

/-!
# Polygon extension complexity tests
-/

namespace MathlibExtTest.Geometry.PolygonExtensionComplexityOpenGardenProblem37341

open MathlibExt.Geometry.PolygonExtensionComplexityOpenGardenProblem37341Wanted

example : ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin n → (Fin 2 → ℝ), ConvexIndependent ℝ v →
    2 * (extensionComplexity (convexHull ℝ (Set.range v)) : ℝ) < n := by
  by_contra! h
  apply linearExtensionComplexityPolygons_refuted
  refine ⟨1 / 2, by norm_num, fun N ↦ ?_⟩
  obtain ⟨n, hn, v, hv, hlarge⟩ := h N
  exact ⟨n, hn, v, hv, by linarith⟩

end MathlibExtTest.Geometry.PolygonExtensionComplexityOpenGardenProblem37341
