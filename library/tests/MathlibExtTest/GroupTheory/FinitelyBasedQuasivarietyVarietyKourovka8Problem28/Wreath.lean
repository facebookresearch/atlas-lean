/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Wreath

open MathlibExt.GroupTheory.QuasivarietyTests

open scoped commutatorElement

example (f : Test) (x y : Point) (hx : x.g = 1) (hy : y.g = 1) :
    (⁅raisePoint f x, raisePoint f y⁆ : Trial f).val.right = 1 := by
  rw [base_comm _ _ (by simpa using hx) (by simpa using hy)]

example (f : Test) (i : Lamp) :
    pairing f (Finsupp.single i 1) (Finsupp.single i 1) = 0 := by
  let : CharP Lamp 2 := lampChar
  simp [pairing_single, CharTwo.add_self_eq_zero, f.zero]
