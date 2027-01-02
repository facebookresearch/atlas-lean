/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.RelativeDiskFamilies
import Mathlib.Tactic

noncomputable section
open Set TopCat DiskFamily Topology

-- In particular the two faces agree in the *same* filler at the common corner.
example {Y : TopCat.{0}} (r j : ℕ)
    (hl : ∀ b : C(diskBoundary.{0} (r + j), Y), ∃ d : C(disk.{0} (r + j), Y),
      ∀ x, d (diskBoundaryInclusion.{0} _ x) = b x)
    (l : C(diskBoundary.{0} r × disk.{0} j, Y)) (s : C(disk.{0} r × diskBoundary.{0} j, Y))
    (agree : ∀ a b, l (a, diskBoundaryInclusion.{0} _ b) = s (diskBoundaryInclusion.{0} _ a, b)) :
    ∃ G : C(disk.{0} r × disk.{0} j, Y), ∀ a b,
      G (diskBoundaryInclusion r a, diskBoundaryInclusion j b) = l (a, diskBoundaryInclusion j b) ∧
      G (diskBoundaryInclusion r a, diskBoundaryInclusion j b) =
        s (diskBoundaryInclusion r a, b) := by
  obtain ⟨G, left, right⟩ := (rectangle_iff r j Y).mpr hl l s agree
  exact ⟨G, fun a b ↦ ⟨left a _, right _ b⟩⟩

end
