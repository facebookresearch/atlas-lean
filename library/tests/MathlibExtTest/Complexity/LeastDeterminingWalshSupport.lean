/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LeastDeterminingWalshSupport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (J S : Finset (Fin n))
    (det : ∀ x y : BoolCube n, (∀ i∈J, x i=y i) → f x=f y) (nz : boolFourierCoeff n f S ≠ 0) :
    S ⊆ J := by
  intro i h; apply (least_determining_walsh_support f).2.1 J |>.mp det
  exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,nz⟩,h⟩
