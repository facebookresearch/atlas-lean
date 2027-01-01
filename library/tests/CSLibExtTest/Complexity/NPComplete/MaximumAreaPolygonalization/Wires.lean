/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

/-!
# A cut inside a subdivided wire
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

private def p : Paths (1 : Equiv.Perm Bool) where
  first b := (0, if b then 0 else 1)
  second b := (4, if b then 0 else 1)
  mid b := if b then [(1, 0), (2, 0), (3, 0)] else [(1, 1)]

private def v : p.Vertex := ⟨true, ⟨2, by decide⟩⟩

private theorem valid : p.OpenAt v where
  subdivided := by intro x; cases x <;> decide
  left := by decide
  right := by decide

example : p.atVertex ((p.wiring v valid).next v) = (3, 0) := by decide

example : p.atVertex ((p.wiring v valid).second false) = (4, 1) := by decide
