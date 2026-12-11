/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubcubeLevelOneWeight
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (z : BoolCube 5) :
    (∑ i : Fin 5, boolFourierCoeff 5
      (fun x => if ∀ j ∈ ({0, 2} : Finset (Fin 5)), x j = z j then 1 else 0) {i} ^ 2) = 1 / 8 := by
  have H := (subcube_level_one_weight ({0, 2} : Finset (Fin 5)) 1 (by decide) z).2
  norm_num at H ⊢; exact H
