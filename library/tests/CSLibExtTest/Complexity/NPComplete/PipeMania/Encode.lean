/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Encode

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The reduction map is polynomial-time even on arbitrary noncanonical input strings. -/
example : ComplexityTheory.IsPolyTime (fun x : List Bool => encodeBoard x) := poly_encodeBoard

/-- The truncated bit string and the empty universe receive different answers. -/
example : pipeManiaDec (encodeBoard [true]) = false ∧
    pipeManiaDec (encodeBoard (BitstringEncoding.bitEncode
      ((0, []) : ExactCoverBy3Sets.ExactCoverBy3SetsInstance))) = true :=
  ⟨reject_undecodable rfl, accept_empty⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
