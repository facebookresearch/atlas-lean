/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneMessageParityBias
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube

example (g : Bool → BoolCube 6 → ℝ) (h : ∀ m x, g m x = 1 ∨ g m x = -1)
    (msg : Finset (Fin 6) → Bool) :
    (𝔼 S, 𝔼 x, g (msg S) x * cubeChi 6 S x)^2 * 64 ≤ 2 := by
  have e := (one_message_parity_bias g h).2.1 msg
  norm_num [Fintype.card_bool] at e; exact e
