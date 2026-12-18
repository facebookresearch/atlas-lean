/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WidthCNFSensitivity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → Bool) (cert : ∀ x, f x=false → ∃ j : Fin 3,
    ∀ y : BoolCube 3, y j=x j → f y=false) :
    (∑ x,(univ.filter fun i => f (flipCoord x i) ≠ f x).card) ≤ 8 := by
  apply width_cnf_sensitivity (w := 1) f; intro x hx; obtain ⟨j,hj⟩ := cert x hx
  exact ⟨{j},by simp,fun y h => hj y (h j (mem_singleton_self _))⟩
