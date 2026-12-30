/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.AdicCompletion.DirectSumZMod
import Mathlib.Data.PNat.Defs

/-!
# Tests for intrinsic completion of cyclic summands

For $p=2$ and $p=3$, test bijectivity and track a nonzero element supported at one index.
-/

open scoped DirectSum

example : Function.Bijective (AdicCompletion.of (Ideal.span {(2 : ℤ)}) (⨁ _ : ℕ+, ZMod 2)) :=
  AdicCompletion.of_bijective_directSum_zmod 2 Nat.prime_two

example : AdicCompletion.of (Ideal.span {(2 : ℤ)}) (⨁ _ : ℕ+, ZMod 2)
    (DirectSum.of (fun _ : ℕ+ ↦ ZMod 2) 1 1) ≠ 0 := by
  apply (map_ne_zero_iff _ (AdicCompletion.of_bijective_directSum_zmod 2 Nat.prime_two).1).2
  exact (map_ne_zero_iff _ (DirectSum.of_injective _)).2 one_ne_zero

example : Function.Bijective (AdicCompletion.of (Ideal.span {(3 : ℤ)}) (⨁ _ : ℕ+, ZMod 3)) :=
  AdicCompletion.of_bijective_directSum_zmod 3 Nat.prime_three

example : AdicCompletion.of (Ideal.span {(3 : ℤ)}) (⨁ _ : ℕ+, ZMod 3)
    (DirectSum.of (fun _ : ℕ+ ↦ ZMod 3) 2 2) ≠ 0 := by
  apply (map_ne_zero_iff _ (AdicCompletion.of_bijective_directSum_zmod 3 Nat.prime_three).1).2
  exact (map_ne_zero_iff _ (DirectSum.of_injective _)).2 (by decide)
