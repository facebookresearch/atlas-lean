/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.AlmostUniversalHashing

open Cslib.Crypto.BoundedUniversalHashing

-- Distinct bits collide at one key and differ at one key, so equality is allowed at ε = 1/2.
private def hashes (i : Fin 2) (x : Bool) := if i = 0 then false else x

example : IsBoundedUniversal hashes (1 / 2) := by
  apply (isBoundedUniversal_iff_hammingDist (by decide) hashes (by constructor <;> norm_num)).2
  intro x y hne
  have h : ∀ a b : Bool, a ≠ b → hammingDist (fun i ↦ hashes i a) (fun i ↦ hashes i b) = 1 := by
    decide
  rw [h x y hne]
  norm_num
