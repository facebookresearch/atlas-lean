/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceHardness

/-! # Boundary cases for the reduction from exact-size VERTEX COVER -/

namespace CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
open Cslib.Complexity.Karp

-- Missing delimiters, missing and extra pair bits, and an oversize cover.
example : vertexCoverToTriangle [true, false] = [] := by decide
example : vertexCoverToTriangle (encodeKG 1 2 []) = [] := by decide
example : vertexCoverToTriangle (encodeKG 0 0 [false]) = [] := by decide
example : vertexCoverToTriangle (encodeKG 2 1 []) = [] := by decide

-- The empty graph must map to a database where a triangle is initially present.
example : triangleQueryResilienceDec (vertexCoverToTriangle (encodeKG 0 0 [])) = true := by
  rw [← vertexCoverToTriangle_correct, vertexCoverDec, kgDec_encodeKG_eq_true]
  exact ⟨rfl, ∅, rfl, fun a => Fin.elim0 a⟩

-- An edge is present, and the exact-size input contributes one deletion beyond its cost.
example : vertexCoverToTriangle (encodeKG 1 2 [true]) =
    bitEncode (coverInstance 6 1 [(0, 1)]) := by decide +kernel

example : Cslib.Complexity.PolyManyOneRed sat3Dec triangleQueryResilienceDec :=
  sat3Dec_polyManyOneRed_triangleQueryResilience

end CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience
