/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ComposeCircuitRestrictions
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (F : (Fin n → Option Bool) → ℝ) :=
  (compose_circuit_restrictions n (fun _ => 1/2) (fun _ => 1/3)
    (fun _ => by constructor <;> norm_num) (fun _ => by constructor <;> norm_num) F).2.2
