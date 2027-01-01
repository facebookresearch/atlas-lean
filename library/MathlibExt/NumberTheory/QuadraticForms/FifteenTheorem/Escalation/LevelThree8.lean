/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Compute
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Escalation.Tree

/-!
# The fifteen theorem: escalation certificate, escalator 8 of dimension three

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Certificate of escalator 8 of dimension 3. -/
def cert3_8 : List ℕ :=
  [0x267888878888788887, 0x259888878888788887, 0x227988878888788887, 0x249788878888788887,
    0x19688978888788887, 0x239878878888788887, 0x229878878888788887, 0x207998878888788887,
    0xA8788977888788887, 0xA8788986888788887, 0x1E8788986888788887, 0x19868887897688887,
    0x239887878888788887, 0x229887878888788887, 0x207989878888788887, 0xA8788978788788887,
    0x219877878888788887, 0x209877878888788887, 0x1F8988977788788887, 0x28788887888879777,
    0x28788887888879867, 0x19767887888879867, 0xA8788988688788887, 0x1E8788988688788887,
    0x19886887888879786, 0x28788887888879876, 0x19776887888879876]

theorem checkEsc_3_8 :
    checkEsc 3 (escalators3.getD 8 []) (truants3.getD 8 0) (boxLower3.getD 8 [])
      (boxBounds3.getD 8 []) cert3_8 escalators4 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
