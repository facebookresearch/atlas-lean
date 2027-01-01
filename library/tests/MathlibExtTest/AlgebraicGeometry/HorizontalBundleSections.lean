/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalBundleSections

open MathlibExt.AlgebraicGeometry SmoothHarmonicBundleGeometry HorizontalCharts
open HorizontalSections HarmonicHorizontalSheaves KahlerClassGeometry
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {B : SmoothComplexBundle n M r} (A : SmoothConnection B)

example (x : M) (i j : Fin B.count) (h : x ∈ B.core.baseSet i ∩ B.core.baseSet j)
    (f : M → FiberCoordinates r) (hf : HorizontalAt A i f x) :
    HorizontalAt A j (fun y => transitionMatrix B j i y *ᵥ f y) x :=
  change_frame A i j h hf (Eventually.of_forall fun _ => rfl)

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [SectionCalculus B A.value]

example (hA : IsFlat B A) (x : M) (e : B.core.Fiber x) :
    ∃ (U : Opens M) (hx : x ∈ U) (s : horizontalModule B A.value U),
      s.val ⟨x, hx⟩ = e ∧ ∀ i, x ∈ B.core.baseSet i → ∀ u,
        connectionValue B A.value i U s.val ⟨x, hx⟩ u = 0 := by
  obtain ⟨U, hx, s, he⟩ := section_exists A hA x e
  exact ⟨U, hx, s, he, fun i hi => s.property.2 i _ hi⟩
