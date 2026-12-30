/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.FourthRoots

/-! # Values at the prime two and its fourth power -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex

example (P : Finset ℕ) (h : 2 ∈ P) (w : P → Fin 4) :
    rootPhase 2 w = I ^ (w ⟨2, h⟩).val := rootPhase_prime Nat.prime_two h w

example (P : Finset ℕ) (h : 2 ∈ P) (w : P → Fin 4) : rootPhase 16 w = 1 := by
  change rootPhase ((2 * 2) * (2 * 2)) w = 1
  rw [rootPhase_mul (by decide) (by decide), rootPhase_mul (by decide) (by decide),
    rootPhase_prime Nat.prime_two h, ← sq, ← sq, ← pow_mul, ← pow_mul, mul_comm (w _).val,
    pow_mul, I_pow_four, one_pow]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
