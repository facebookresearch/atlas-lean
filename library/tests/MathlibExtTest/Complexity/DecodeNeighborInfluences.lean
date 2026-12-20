/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DecodeNeighborInfluences
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} [NeZero n] (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1) (i : Fin n) :=
  decode_neighbor_influences (U := Unit) (V := Unit) (R := Unit) (fun _ _ => ())
    (fun _ _ => Equiv.refl _) (fun _ => f) (fun _ => hf) (fun _ => i) (1/2)
    (by constructor <;> norm_num)
