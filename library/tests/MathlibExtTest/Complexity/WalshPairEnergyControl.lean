/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshPairEnergyControl
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (B : Finset (Finset (Fin n))) :
    (𝔼 x, 𝔼 y, f x*f y*(∑ S∈B,cubeChi n S x*cubeChi n S y)) =
      ∑ S∈B, boolFourierCoeff n f S^2 := (walsh_pair_energy_control f B).1

example {n : ℕ} (f : BoolCube n → ℝ) (B : Finset (Finset (Fin n))) :
    let P := fun x => ∑ S∈B, boolFourierCoeff n f S*cubeChi n S x
    (𝔼 x, (f x*P x-(∑ S∈B, boolFourierCoeff n f S^2))) = 0 := by
  exact (walsh_pair_energy_control f B).2.1
