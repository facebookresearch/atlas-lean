/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityCollisionSupport
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [Nonempty I] (G : I → BoolCube 3) (F : Finset (Finset (Fin 3)))
    (non : F.Nonempty) (bias : ∀ S ∈ F, ∀ T ∈ F, S≠T →
      |𝔼 i,cubeChi 3 S (G i)*cubeChi 3 T (G i)| ≤ 0) : F.card ≤ (univ.image G).card := by
  have h := (parity_collision_support G F non 0 le_rfl bias).2
  simpa using h
