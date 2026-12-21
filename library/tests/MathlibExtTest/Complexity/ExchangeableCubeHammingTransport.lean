/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExchangeableCubeHammingTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example (n m : ℕ) (a : Fin m → Fin (n+1)) (ma : Monotone a) :
    let seg := fun (k : Fin (n+1)) (π : Equiv.Perm (Fin n)) =>
      (univ.filter fun i : Fin n => i.val<k.val).map π.toEmbedding
    (𝔼 i : Fin m,𝔼 π : Equiv.Perm (Fin n),((seg (a i) π ∆ seg (a i) π).card:ℝ))=0 := by
  intro seg; simpa only [sub_self,abs_zero,sum_const_zero] using
    (exchangeable_cube_hamming_transport n m a a ma ma).1
