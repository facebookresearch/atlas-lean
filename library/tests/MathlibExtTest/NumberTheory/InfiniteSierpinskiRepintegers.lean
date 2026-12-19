/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Set.Finite.Basic
import MathlibExt.NumberTheory.InfiniteSierpinskiRepintegers
import MathlibExt.NumberTheory.RepintegerCongruences
import MathlibExt.NumberTheory.SierpinskiRepinteger18107

/-! # Tests for infinitely many Sierpiński repintegers -/

namespace MathlibExtTest.NumberTheory.InfiniteSierpinskiRepintegers

open MetaMathlibExt

-- For modulus 3, the three possible block-radix residues are 0, 1 and 2, respectively.
example : repstring 3 1 0 7 = 1093 ∧ 1093 ≡ 1 [MOD 3] := by
  rw [repinteger_eq_sum (by decide)]
  decide +kernel

example : repstring 4 1 0 7 = 5461 ∧ 5461 ≡ 1 [MOD 3] := by
  rw [repinteger_eq_sum (by decide)]
  decide +kernel

example : repstring 2 1 0 7 = 127 ∧ 127 ≡ 1 [MOD 3] := by
  rw [repinteger_eq_sum (by decide)]
  decide +kernel

-- Check the public residue lemma at the same three block radices.
example : repstring 3 1 0 7 ≡ 1 [MOD 3] :=
  repinteger_modEq Nat.prime_three (by decide) (by decide) (by decide) (by decide)

example : repstring 4 1 0 7 ≡ 1 [MOD 3] :=
  repinteger_modEq Nat.prime_three (by decide) (by decide) (by decide) (by decide)

example : repstring 2 1 0 7 ≡ 1 [MOD 3] :=
  repinteger_modEq Nat.prime_three (by decide) (by decide) (by decide) (by decide)

-- The residue for 25 copies of the 15-bit block is odd and has a covering divisor for
-- every exponent residue modulo 24 (each listed prime divides 2 ^ 24 - 1).
example : repstring 2 18107 0 25 ≡ 8007257 [MOD 11184810] ∧ Odd 8007257 ∧
    ∀ r : Fin 24, ∃ p ∈ [3, 7, 5, 17, 13, 241],
      2 ≤ p ∧ 2 ^ 24 ≡ 1 [MOD p] ∧ p ∣ 8007257 * 2 ^ r.val + 1 ∧
        p < 8007257 * 2 ^ r.val + 1 := by
  rw [repinteger_eq_sum (by decide)]
  refine ⟨by decide +kernel, by decide, by decide⟩

-- The concrete binary progression is infinite independently, by Theorem 3.5.
example : {t : ℕ | 1 ≤ t ∧ IsSierpinskiNumber (repstring 2 18107 0 t)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  refine ⟨25 + 56 * M, ⟨by omega, isSierpinskiNumber_repstring_18107 ?_⟩, by omega⟩
  exact (Nat.ModEq.refl 25).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 56 M))

-- A client at the minimum base, requesting a repetition count beyond any given bound.
example {k M : ℕ} {S : Finset (ℕ × ℕ × ℕ)} (hk : IsSierpinskiNumber k)
    (hS : IsSierpinskiCoveringData k S) :
    ∃ t > M, 1 ≤ t ∧ IsSierpinskiNumber (repstring 2 k 0 t) := by
  obtain ⟨t, ht, hMt⟩ := (infinite_sierpinski_repintegers hk hS le_rfl).exists_gt M
  exact ⟨t, hMt, ht⟩

end MathlibExtTest.NumberTheory.InfiniteSierpinskiRepintegers
