/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.TestWords

open MathlibExt.GroupTheory.QuasivarietyTests

example : ∃ φ : Word →* Trial (cycleTest 5),
    let x := FreeGroup.of 0
    let y := FreeGroup.of 1
    φ (delta x y x y x) ≠ φ (delta x y x y (x^5)) :=
  cycle_failure (by decide)

example (f : Test) (φ : Word →* Trial f) (x y v b s : Word) :
    Pass f ((project f).comp φ) (squareComm x y) (cubeComm v b) s s :=
  (delta_iff φ x y v b s s).mp rfl
