/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Emitter

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt BitstringEncoding

example (bits : List Bool) :
    bitDecode (emit (true :: true :: false :: true :: false :: bits)) =
      some (grid 1 2 bits) := by
  rw [show true :: true :: false :: true :: false :: bits =
    List.replicate 2 true ++ false :: (List.replicate 1 true ++ false :: bits) from rfl,
    emit_header, bitDecode_bitEncode]

example : ComplexityTheory.IsPolyTime emit := emit_poly
