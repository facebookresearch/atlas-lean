/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MeasurableChromaticNumberPlane

namespace EuclideanGeometry

open MeasureTheory

private def paletteSizes : Set ℕ :=
  {k | 0 < k ∧ ∃ c : EuclideanSpace ℝ (Fin 2) → Fin k,
    (∀ x y, dist x y = 1 → c x ≠ c y) ∧ ∀ i, NullMeasurableSet {x | c x = i} volume}

example (n : ℕ) (h : IsLeast paletteSizes n) : measurableChromaticNumberPlane = n := by
  apply le_antisymm
  · exact sInf_le ⟨n, h.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (h.2 hk)

example (h : paletteSizes = ∅) : measurableChromaticNumberPlane = ⊤ := by
  change sInf ((Nat.cast : ℕ → ℕ∞) '' paletteSizes) = ⊤
  rw [h, Set.image_empty, sInf_empty]

end EuclideanGeometry
