/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.SiteTable

/-!
# Preservation of the attachment at the moving terminal
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

private def cable : Paths (1 : Equiv.Perm Bool) where
  first b := (20, if b then 0 else 10)
  second b := (24, if b then 0 else 10)
  mid b := if b then [(21,0), (22,0), (23,0)] else [(22,10)]

private def cut : cable.Vertex := ⟨true, ⟨1, by decide⟩⟩

private theorem opening : Paths.Opening cut where
  subdivided := by intro x; cases x <;> decide
  left := by decide
  right := by decide
  index := rfl
  room := by decide

example : (Paths.site (Equiv.swap true false) cut (cable.advance cut)).wire = (23,0) := by
  rw [Paths.site, opening.root_incident]
  change Paths.coord cut (Paths.exit cut) = _
  rw [Paths.coord, ite_eq_right opening.exit_ne]
  rfl

example : Paths.batch (Equiv.swap true false) cut (cable.advance cut) = 0 := by
  simp [Paths.batch]
