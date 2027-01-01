/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Compile

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- The reduction sends the empty bit string to a decodable KINGDOMINO instance. -/
example : (bitDecode (α := KingdominoInstance) (Reduction.encode [])).isSome := by
  obtain ⟨n, es, h, _, _⟩ := Reduction.encode_spec []
  rw [h, bitDecode_bitEncode]
  rfl
