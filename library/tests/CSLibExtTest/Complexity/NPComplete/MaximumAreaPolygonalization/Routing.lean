/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Routing

/-!
# Adjacency at the two ends of the cut
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

private def line : Paths (1 : Equiv.Perm Bool) where
  first b := (0, if b then 0 else 1)
  second b := (4, if b then 0 else 1)
  mid b := if b then [(1, 0), (2, 0), (3, 0)] else [(2, 1)]

private def cut : line.Vertex := ⟨true, ⟨1, by decide⟩⟩

private theorem opened : line.OpenAt cut where
  subdivided := by intro x; cases x <;> decide
  left := by decide
  right := by decide

private def toggleContact : Equiv.Perm Bool := Equiv.swap true false

example : line.advance cut ∉ line.incident toggleContact cut cut := by
  rw [Paths.incident_iff opened (by decide)]
  intro h
  rcases h with ⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨i, h, _⟩⟩
  · exact h rfl
  · exact absurd h (by decide)
  · cases i <;> exact absurd h (by decide)

example : (cut :: line.incident toggleContact cut cut).Nodup :=
  Paths.incident_nodup opened (by intro i; cases i <;> decide) cut
