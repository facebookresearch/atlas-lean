/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Unpack
public import CSLibExt.Complexity.NPComplete.HPFolding.Encoder
import CSLibExt.Complexity.NPComplete.HPFolding.Pack
import CSLibExt.Complexity.NPComplete.HPFolding.Place

/-!
# A reduction to HP folding on the square lattice
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt.BitstringEncoding

theorem answer (s : List Bool) :
    Cslib.CookLevin.satDec s = hpFoldingDec 2 (bitEncode (input s).problem) := by
  obtain ⟨hv, h⟩ := input_spec s
  rw [Bool.eq_iff_iff, h]
  simp only [hpFoldingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨pack _ hv, fun hf => unpack _ hv (place _ hf).some⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
