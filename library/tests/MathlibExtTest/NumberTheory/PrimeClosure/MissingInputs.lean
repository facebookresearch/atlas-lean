/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.MissingInputs

open Finset MathlibExt.NumberTheory.PrimeClosure

example {N : ℕ} [NeZero N] (c : ℝ) (B : Finset (ZMod N)) :
    pairs (fun _ => c) (fun _ => c) B = (B.card : ℝ) * N * c ^ 2 := by
  rw [group_pairs]
  simp [ZMod.card, sq, mul_assoc]
