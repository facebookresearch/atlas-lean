/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddSupportWalshParity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (x : BoolCube 3) (S : Finset (Fin 3)) :
    1/8 ≤ |boolFourierCoeff 3 (fun y => if y∈({x} : Finset _) then (1:ℝ) else 0) S| := by
  have h := ((odd_support_walsh_parity 3 {x} S).2.2 (by simp)).1
  norm_num at h ⊢; exact h
