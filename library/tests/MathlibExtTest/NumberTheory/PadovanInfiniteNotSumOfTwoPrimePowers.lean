/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadovanInfiniteNotSumOfTwoPrimePowers

namespace MetaMathlibExt

-- The theorem supplies an index beyond any prescribed bound.
example (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ¬ IsSumOfTwoPrimePowers (shiftedPadovanSequence k : ℤ) := by
  obtain ⟨k, hk, hkN⟩ :=
    shiftedPadovan_infinite_not_isSumOfTwoPrimePowers.exists_notMem_finite (Set.finite_Iic N)
  exact ⟨k, by simpa using hkN, hk⟩

-- The first index of the class is 45752. Independently of the Van der Laan theorem,
-- compute its residue modulo twice the odd modulus and apply the residue obstruction.
example : shiftedPadovanSequence 45752 % 11184810 = 4384979 ∧
    ¬ IsSumOfTwoPrimePowers (shiftedPadovanSequence 45752 : ℤ) := by
  obtain ⟨h2, hodd⟩ := shiftedPadovanSequence_progression_modEq 0
  simp only [zero_mul, add_zero] at h2 hodd
  have hres : shiftedPadovanSequence 45752 ≡ 4384979 [MOD 11184810] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5592405)).mp
      ⟨h2.trans (by decide), hodd⟩
  have hrem : shiftedPadovanSequence 45752 % 11184810 = 4384979 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 4384979 < 11184810)] using hres
  exact ⟨hrem, not_isSumOfTwoPrimePowers_of_padovan_residues h2 hodd⟩

-- A client can choose an index in the class beyond both its bound and the supplied cutoff.
example (N : ℕ) : ∃ k : ℕ, N < k ∧ k ≡ 45752 [MOD 967206240] ∧
    ¬ IsSumOfTwoPrimePowers (shiftedPadovanSequence k : ℤ) := by
  obtain ⟨K, hK⟩ := vanDerLaan_not_isSumOfTwoPrimePowers_of_modEq.2
  let k := 45752 + (N + K + 1) * 967206240
  have hk : k ≡ 45752 [MOD 967206240] := Nat.add_mul_modulus_modEq_iff.mpr .rfl
  exact ⟨k, by dsimp [k]; omega, hk, hK k (by dsimp [k]; omega) hk⟩

end MetaMathlibExt
