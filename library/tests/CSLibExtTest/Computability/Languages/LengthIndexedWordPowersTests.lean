/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.LengthIndexedWordPowers

/-! # Client and boundary tests for length-indexed word powers -/

namespace Cslib.Language.LengthIndexedWordPowersTests

variable {α : Type*} {L : Language α}

private def rootsAt (k : ℕ → ℕ) (L : Language α) : Language α :=
  {w | ((FreeMonoid.ofList w) ^ k w.length).toList ∈ L}

example (hL : L.IsRegular) : (rootsAt id L).IsRegular := IsRegular.pow_length hL

example (hL : L.IsRegular) : (rootsAt (fun n ↦ 2 ^ n) L).IsRegular :=
  IsRegular.pow_two_pow_length hL

example (hL : L.IsRegular) : (rootsAt Nat.fib L).IsRegular := IsRegular.pow_fib_length hL

-- The empty word tests membership of the empty word for every exponent, even zero.
example (k : ℕ → ℕ) : [] ∈ rootsAt k L ↔ [] ∈ L := by
  change ((1 : FreeMonoid α) ^ k 0).toList ∈ L ↔ [] ∈ L
  simp

-- At length two the three exponents are 2, 4, and 1. Use two distinct letters
-- so the tests also distinguish word concatenation from letterwise repetition.
example (K : Language Bool) :
    [false, true] ∈ rootsAt id K ↔ [false, true, false, true] ∈ K := Iff.rfl

example (K : Language Bool) : [false, true] ∈ rootsAt (fun n ↦ 2 ^ n) K ↔
    [false, true, false, true, false, true, false, true] ∈ K := Iff.rfl

example (K : Language Bool) : [false, true] ∈ rootsAt Nat.fib K ↔ [false, true] ∈ K := Iff.rfl

example : Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 := ⟨Nat.fib_zero, Nat.fib_one⟩

end Cslib.Language.LengthIndexedWordPowersTests
