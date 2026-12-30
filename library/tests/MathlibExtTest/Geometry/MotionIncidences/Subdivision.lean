/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Subdivision

/-! # The crossing-count condition at scale two -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset Line) :
    ∃ (B : Finset (List Bool)) (m : List Bool → ℕ),
      (edges S).card ≤ 90 * S.card * cutoff S.card + ∑ s ∈ B, m s ∧
      ∀ s ∈ B, 8 * m s ≤ (edges S).card := by
  obtain ⟨B, _, m, _, h, hb⟩ := subdivision S 1
  exact ⟨B, m, h, fun s hs => (hb s hs).1⟩

end MathlibExt.Geometry.MotionIncidences
