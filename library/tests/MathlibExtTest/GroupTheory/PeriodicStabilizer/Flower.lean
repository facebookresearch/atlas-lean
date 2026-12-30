/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Flower

/-! Reading two noncommuting elements and then the inverse product. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] (x y : G) :
    Balanced ([0, 1, 2] : List (Fin 3)).formPerm
      (fun d => if d = 0 then x else if d = 1 then y else (x * y)⁻¹) 0 := by
  apply Circuit.balanced (circuit_formPerm (by decide))
  simp [← mul_assoc]
