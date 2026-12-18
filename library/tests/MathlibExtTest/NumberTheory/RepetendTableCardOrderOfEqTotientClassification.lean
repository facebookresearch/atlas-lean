/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableCardOrderOfEqTotientClassification
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum

/-!
# Tests for moduli with exactly `φ L` units of even order `L`

The examples use the two theorems to rule out moduli: `15` and `8` do not have exactly `φ 2 = 1`
unit of order two, and `35` does not have exactly two bases `1 ≤ b < 35` of order six.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableCardOrderOfEqTotientClassification

/-- `15 = 3 * 5` is neither `4` nor `t * q` for an odd prime power `q` and `t ∈ {1, 2}`. -/
example : (Finset.univ.filter fun u : (ZMod 15)ˣ => orderOf u = 2).card ≠ Nat.totient 2 := by
  intro h
  rcases MetaMathlibExt.card_orderOf_eq_totient_classification 2 15 (by norm_num) h dvd_rfl with
    ⟨h4, -⟩ | ⟨t, q, ht, hn, -, hq, -⟩
  · omega
  · rcases ht with rfl | rfl
    · rw [one_mul] at hn
      subst hn
      obtain ⟨p, -, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp hq
      have h3 := hu 3 ⟨Nat.prime_three, by norm_num⟩
      have h5 := hu 5 ⟨Nat.prime_five, by norm_num⟩
      omega
    · omega

/-- `8 = 2 ^ 3` is neither `4` nor `t * q` for an odd prime power `q` and `t ∈ {1, 2}`. -/
example : (Finset.univ.filter fun u : (ZMod 8)ˣ => orderOf u = 2).card ≠ Nat.totient 2 := by
  intro h
  rcases MetaMathlibExt.card_orderOf_eq_totient_classification 2 8 (by norm_num) h dvd_rfl with
    ⟨h4, -⟩ | ⟨t, q, ht, hn, hodd, -⟩
  · omega
  · obtain ⟨r, rfl⟩ := hodd
    rcases ht with rfl | rfl <;> omega

/-- `35 = 5 * 7` is of neither form of the classification of moduli with two bases of order six. -/
example :
    ((Finset.Ico 1 35).filter fun b => Nat.Coprime b 35 ∧ orderOf (b : ZMod 35) = 6).card ≠ 2 := by
  intro h
  rcases MetaMathlibExt.eq_of_card_small_bases_orderOf_six_eq_two 35 h with
    ⟨k, t, ht, hn, -⟩ | ⟨p, k, t, hp, hp6, hk, ht, hn⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases ht with rfl | rfl <;> simp at hn
    · have h3 : 3 ∣ 35 := hn ▸ Dvd.dvd.mul_right (dvd_pow_self 3 hk.ne') t
      omega
  · have hpd : p ∣ 35 := hn ▸ Dvd.dvd.mul_right (dvd_pow_self p hk.ne') t
    rw [show (35 : ℕ) = 5 * 7 by norm_num] at hpd
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h5 | h7
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5
      omega
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
      subst hp7
      rcases ht with rfl | rfl
      · rcases k with _ | _ | k
        · omega
        · norm_num at hn
        · have : 49 ≤ 7 ^ (k + 2) := by
            calc 49 = 7 ^ 2 := by norm_num
              _ ≤ 7 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · omega

end MathlibExtTest.NumberTheory.RepetendTableCardOrderOfEqTotientClassification
