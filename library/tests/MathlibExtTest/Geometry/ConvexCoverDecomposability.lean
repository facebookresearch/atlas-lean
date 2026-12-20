/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ConvexCoverDecomposability

/-! Multiplicity counts indices even for identical translates. At multiplicity zero the
empty family qualifies but cannot be split into two coverings. -/

namespace MathlibExt.Geometry.ConvexCoverDecomposabilityOWR2090Problem017Wanted

example : IsMultipleCovering Set.univ 2 (fun _ : Fin 2 ↦ (0 : Plane)) := by
  intro x
  simp

example (P : Set Plane) : IsMultipleCovering P 0 (fun _ : Fin 0 ↦ (0 : Plane)) ∧
    ¬ ∃ s, CoversPlane P (fun _ : Fin 0 ↦ 0) s ∧ CoversPlane P (fun _ : Fin 0 ↦ 0) sᶜ := by
  constructor
  · intro x
    simp
  · rintro ⟨s, hs, -⟩
    obtain ⟨i, -⟩ := hs 0
    exact Fin.elim0 i

end MathlibExt.Geometry.ConvexCoverDecomposabilityOWR2090Problem017Wanted
