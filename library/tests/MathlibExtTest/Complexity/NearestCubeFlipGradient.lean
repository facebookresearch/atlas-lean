/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearestCubeFlipGradient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (g : BoolCube n → ℝ) (t : ℝ) :
    let A := fun (_ : Fin n) (_ : BoolCube n) => t
    let b := fun S : Finset (Fin n) => (∑ i∈S, boolFourierCoeff n (A i) S) / S.card
    let fit := fun x => ∑ S, b S * cubeChi n S x
    let loss := fun h : BoolCube n → ℝ => ∑ i : Fin n, 𝔼 x, ((h x-h (flipCoord x i))/2-t)^2
    loss fit ≤ loss g := by
  intro A b fit loss
  have h := (nearest_cube_flip_gradient A).2.2.1 g
  change loss g = loss fit + _ at h
  rw [h]; exact le_add_of_nonneg_right (boolTotalInfluence_nonneg _)
