/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityOnTheAndTest
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- Every one-coordinate parity passes the AND check.
example {n : ℕ} (i : Fin n) :
    let parity := fun x : Fin n → Bool => (∏ j ∈ ({i} : Finset (Fin n)),
      (if x j then (-1 : ℝ) else 1)) = -1
    (𝔼 x : Fin n → Bool × Bool, if (parity (fun j => (x j).1) ∧ parity (fun j => (x j).2)) ↔
      parity (fun j => (x j).1 && (x j).2) then (1 : ℝ) else 0) = 1 := by
  intro parity
  convert and_test_parity_probability ({i} : Finset (Fin n)) using 1; norm_num
