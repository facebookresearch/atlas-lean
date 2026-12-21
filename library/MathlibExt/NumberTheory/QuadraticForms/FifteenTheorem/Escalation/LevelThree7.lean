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
# The fifteen theorem: escalation certificate, escalator 7 of dimension three

Each certificate entry is a natural number encoding an integer matrix `U` (hexadecimal
digits, offset by `8`) and the index of the next escalator, above those digits; see
`decodeCols` and `decodeIdx`. The entries list, in box order, the columns whose extended Gram
matrix takes no negative value at `witR`. Generated data, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Part 0 of `cert3_7`. -/
def cert3_7_0 : List ℕ :=
  [0x1D7888878888788887, 0x1C9888878888788887, 0x189788878888788887, 0x149788878888788887,
    0xF9688878888788887, 0xD8988958888788887, 0x1B9878878888788887, 0x1A9878878888788887,
    0x199778878888788887, 0x119778878888788887, 0xC9678878888788887, 0x8878967895788887,
    0x159868878888788887, 0x149868878888788887, 0x139768878888788887, 0xE9768878888788887,
    0x78788966888788887, 0xC9858878888788887, 0xB9858878888788887, 0xA9758878888788887,
    0x8878975896588887, 0x1B9887878888788887, 0x1A9887878888788887, 0x199787878888788887,
    0x119787878888788887, 0xC9687878888788887, 0x8878888796879587, 0x189877878888788887,
    0x179877878888788887, 0x159777878888788887, 0x169777878888788887, 0x99677878888788887,
    0x129867878888788887, 0x119867878888788887, 0x109767878888788887, 0xB9767878888788887,
    0x18788887888879667, 0x99857878888788887, 0x89857878888788887, 0x78788975788788887,
    0x159886878888788887, 0x149886878888788887, 0x139786878888788887, 0xE9786878888788887,
    0x78788968688788887, 0x129876878888788887, 0x119876878888788887, 0x109776878888788887,
    0xB9776878888788887, 0x18788887888879676, 0xF9866878888788887, 0xE9866878888788887,
    0x99766878888788887, 0xD8988966688788887, 0x18788887888879856, 0x8878888798569756,
    0xC9885878888788887, 0xB9885878888788887, 0xA9785878888788887, 0x8878888797859685,
    0x99875878888788887, 0x89875878888788887, 0x78788977588788887, 0x18788887888879865]

/-- Part 1 of `cert3_7`. -/
def cert3_7_1 : List ℕ :=
  [0x8878888798659765]

/-- Certificate of escalator 7 of dimension 3. -/
def cert3_7 : List ℕ :=
  cert3_7_0
    ++ cert3_7_1

theorem checkEsc_3_7 :
    checkEsc 3 (escalators3.getD 7 []) (truants3.getD 7 0) (boxLower3.getD 7 [])
      (boxBounds3.getD 7 []) cert3_7 escalators4 = true := by
  decide +kernel

end MathlibExt.NumberTheory.FifteenTheorem
