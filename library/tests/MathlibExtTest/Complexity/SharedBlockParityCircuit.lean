/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedBlockParityCircuit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (x : Fin 2 → BoolCube 2) :
    (∃ b ∈ (univ.filter fun u : BoolCube 2 => cubeChi 2 univ u = 1),
      ∀ i u, decide (cubeChi 2 univ u = 1) ≠ b i → ∃ j, x i j ≠ u j) ↔
      (∏ i, ∏ j, cubeVal (x i j)) = 1 := by
  exact (shared_block_parity_circuit 2 2 (by decide) (by decide)).2.1 x
