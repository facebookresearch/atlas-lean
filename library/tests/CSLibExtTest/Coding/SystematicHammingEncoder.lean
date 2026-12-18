/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SystematicHammingEncoder
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace SystematicHammingTest

open Cslib.CodingTheory.SystematicHamming Cslib.CodingTheory.LinearCode Matrix

-- Select columns 110 and 111 among the four data positions. Their vector sum is 001, so
-- the third parity bit is set. The actual label-check matrix accepts the resulting word.
private def msg (v : Data 3) : ZMod 2 := if v.val 0 = 1 ∧ v.val 1 = 1 then 1 else 0
private def word : Data 3 ⊕ Fin 3 → ZMod 2 := Sum.elim msg ![0, 0, 1]

example : encode (generator 3) msg = word ∧ syndrome (fun i j ↦ (label 3 j).val i) word = 0 := by
  decide +kernel

-- Copying the data bits does not certify that a received word is valid: changing the middle
-- parity bit leaves the extracted data unchanged but produces a nonzero syndrome.
example : let corrupt : Data 3 ⊕ Fin 3 → ZMod 2 := Sum.elim msg ![0, 1, 1]
    corrupt ∘ Sum.inl = msg ∧ syndrome (fun i j ↦ (label 3 j).val i) corrupt = ![0, 1, 0] := by
  decide +kernel

-- At r=2 exactly the column 11 remains for data; r=3 has four data positions.
example : Fintype.card (Data 2) = 1 ∧ Fintype.card (Data 3) = 4 := by decide +kernel

end SystematicHammingTest
