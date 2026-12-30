/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HotaruBeamMemNP

namespace MetaMathlibExt.Complexity.NPComplete.HotaruBeam

open MetaMathlibExt.BitstringEncoding

example : hotaruBeamDec ∈ Cslib.Complexity.NP := hotaruBeam_mem_NP

-- A single firefly can reach itself around the square, making three bends. The raw input
-- writes the direction 2 as [false] instead of the canonical [false, true].
private def square : HotaruBeamInstance :=
  ([true, true], [true, true], [((1, 0), 2, true, 3)])

private def rawSquare : List Bool :=
  delimit (bitEncode square.1) ++ (delimit (bitEncode square.2.1) ++
    delimit (delimit (bitEncode ((1, 0) : Point)) ++ (delimit [false] ++ bitEncode (true, 3))))

private def loopCert : Cert := [((0, 0), [(0, 0), (0, 1), (1, 1), (1, 0)])]

example : verify (rawSquare, bitEncode loopCert) = true := by
  have hx : bitDecode rawSquare = some square := rfl
  apply (verify_iff hx (bitDecode_bitEncode loopCert)).mpr
  simp [Pass, WellFormed, square, row, loopCert, BeamOK, IsStep, Adjacent, bends]
  refine ⟨⟨?_, by decide, by decide⟩, by decide⟩
  grind

-- Two separate loops cannot certify connectivity: firefly 1 has no lower-ranked neighbour.
example : verify (bitEncode (([true, true, true, true], [true, true],
    [((1, 0), 2, true, 3), ((3, 0), 2, true, 3)]) : HotaruBeamInstance),
    bitEncode (loopCert ++ [((1, 1), [(2, 0), (2, 1), (3, 1), (3, 0)])])) = false := by
  rw [Bool.eq_false_iff]
  intro accepted
  have h := (verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mp accepted
  have bad := h.2.2.2.2 1 (by decide)
  revert bad
  decide

-- A truncated certificate is rejected before testing its rows.
example : verify (rawSquare, [true]) = false := by
  have h : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.HotaruBeam
