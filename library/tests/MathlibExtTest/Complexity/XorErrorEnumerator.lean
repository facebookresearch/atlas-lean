/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.XorErrorEnumerator
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example : (𝔼 x : BoolCube 1, (0:ℝ)^((univ.filter fun j : Fin 2 =>
      cubeChi 1 {0} x ≠ cubeVal (decide (j=0))).card)) = 0 := by
  apply expect_eq_zero; intro x _; apply zero_pow
  apply (card_pos.mpr ?_).ne'; cases q : x 0
  · exact ⟨0,by norm_num [cubeChi,q]⟩
  · exact ⟨1,by norm_num [cubeChi,q]⟩

example (z : ℝ) := xor_error_enumerator (n := 1) (fun _ : Fin 2 => ({0} : Finset (Fin 1)))
  (fun j => decide (j=0)) z
