/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BinaryCspDefs

namespace MetaMathlibExt.Complexity.NPComplete.BinaryCsp

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : BinaryCspInstance) :
    binaryCspDec (bitEncode i) = true ↔
      WellFormed i ∧ BinaryCspFeasible i := by
  simp [binaryCspDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : BinaryCspInstance)
    (h : ¬ WellFormed i) : binaryCspDec (bitEncode i) = false := by
  simp [binaryCspDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : binaryCspDec [true] = false := by
  have h : bitDecode (α := BinaryCspInstance) [true] = none := rfl
  simp [binaryCspDec, h]

/-- Domains `{0, 1}` and `{1}` with the constraint allowing only `(0, 1)`: take `a = (0, 1)`. -/
example : binaryCspDec (bitEncode ([[0, 1], [1]], [(0, 1, [(0, 1)])])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [0, 1], rfl, by decide, by decide⟩

/-- With domain `{1}` for the second variable, the only allowed pair `(0, 0)` is out of reach. -/
example : ¬ BinaryCspFeasible ([[0, 1], [1]], [(0, 1, [(0, 0)])]) := by
  rintro ⟨a, ha, hd, hc⟩
  have h1 := hd 1 (by decide)
  have h2 := hc _ (List.mem_singleton_self _)
  simp only [List.getD_eq_getElem?_getD, List.mem_singleton, Prod.ext_iff] at h1 h2
  simp_all

/-- A constraint naming a third variable is malformed, so the instance is rejected. -/
example : binaryCspDec (bitEncode ([[0], [0]], [(0, 2, [(0, 0)])])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.BinaryCsp
