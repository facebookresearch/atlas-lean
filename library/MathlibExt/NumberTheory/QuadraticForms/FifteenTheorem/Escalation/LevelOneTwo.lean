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
# The fifteen theorem: escalation certificate, dimensions one and two

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Certificate of escalator 0 of dimension 1. -/
def cert1_0 : List ℕ :=
  [0x7887, 0x19787]

theorem checkEsc_1_0 :
    checkEsc 1 (escalators1.getD 0 []) (truants1.getD 0 0) (boxLower1.getD 0 [])
      (boxBounds1.getD 0 []) cert1_0 escalators2 = true := by
  decide +kernel

/-- Certificate of escalator 0 of dimension 2. -/
def cert2_0 : List ℕ :=
  [0x788878887, 0x1988878887, 0x2978878887, 0x3978968887, 0x4987878887, 0x5987878887, 0x6878977887,
    0x7878887986, 0x3887986976]

theorem checkEsc_2_0 :
    checkEsc 2 (escalators2.getD 0 []) (truants2.getD 0 0) (boxLower2.getD 0 [])
      (boxBounds2.getD 0 []) cert2_0 escalators3 = true := by
  decide +kernel

/-- Certificate of escalator 1 of dimension 2. -/
def cert2_1 : List ℕ :=
  [0x8788878887, 0x7978878887, 0x7987878887, 0x3878887977]

theorem checkEsc_2_1 :
    checkEsc 2 (escalators2.getD 1 []) (truants2.getD 1 0) (boxLower2.getD 1 [])
      (boxBounds2.getD 1 []) cert2_1 escalators3 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
