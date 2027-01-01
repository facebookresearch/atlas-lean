/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeRevealOrderCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (m : ℕ) :
    let P := fun x => ∑ S ∈ (univ : Finset (Fin n)).powerset,
      boolFourierCoeff n f S * cubeChi n S x
    (∑ _t : Fin m, 𝔼 x, (f x-P x)^2) = 0 := by
  intro P
  have eq := (cube_reveal_order_cost f).1 m (fun _ => univ)
  simpa [P] using eq
