/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-!
# Square roots of the reversal permutation

If the reversal permutation `i ↦ n - 1 - i` of `Fin n` is the square of a permutation, then
`n ≡ 0` or `1 (mod 4)`. The reversal is an involution with `⌊n / 2⌋` transpositions; being a
square it is even, so `⌊n / 2⌋` is even.

## Main results

* `Fin.mod_four_eq_zero_or_one_of_mul_self_eq_revPerm`
-/

@[expose] public section

open Equiv Perm Finset

namespace Fin

/-- If `σ * σ = Fin.revPerm` for a permutation `σ` of `Fin n`, then `n % 4 = 0 ∨ n % 4 = 1`. -/
theorem mod_four_eq_zero_or_one_of_mul_self_eq_revPerm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (h : σ * σ = @Fin.revPerm n) : n % 4 = 0 ∨ n % 4 = 1 := by
  have hsign : Equiv.Perm.sign (@Fin.revPerm n) = 1 := by
    have h1 := congr_arg Equiv.Perm.sign h
    rw [map_mul] at h1
    have h2 : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
    exact h1.symm.trans h2
  by_cases hn : n ≤ 1
  · interval_cases n <;> omega
  · have hn2 : 2 ≤ n := by omega
    have hrev_sq : (@Fin.revPerm n) ^ 2 = 1 := by
      ext x; simp [pow_two, mul_apply, Fin.revPerm_apply, Fin.rev_rev]
    have hrev_ne_one : (@Fin.revPerm n) ≠ 1 := by
      intro heq
      have h0 : (@Fin.revPerm n) (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by rw [heq]; simp
      simp only [Fin.revPerm_apply, Fin.rev, Fin.ext_iff] at h0
      omega
    have hord : orderOf (@Fin.revPerm n) = 2 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hrev_sq
      have hne1 : orderOf (@Fin.revPerm n) ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
      rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 2) _ hdvd) with h | h
      · exact absurd h hne1
      · exact h
    have hprime : Nat.Prime (orderOf (@Fin.revPerm n)) := by rw [hord]; decide
    obtain ⟨k, hct⟩ := cycleType_prime_order hprime
    rw [hord] at hct
    rw [sign_of_cycleType, hct] at hsign
    simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul] at hsign
    have hk1 : (-1 : ℤˣ) ^ (k + 1) = 1 := by
      have h3 : (k + 1) * 2 + (k + 1) = (k + 1) * 3 := by ring
      rw [h3, pow_mul] at hsign
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (k + 1)) with hx | hx
      · exact hx
      · exfalso; exact absurd (hx ▸ hsign) (by decide)
    have heven : Even (k + 1) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have : (-1 : ℤˣ) ^ (k + 1) = -1 := Odd.neg_one_pow hodd
      rw [this] at hk1
      exact absurd hk1 (by decide)
    have hsup := sum_cycleType (@Fin.revPerm n)
    rw [hct, Multiset.sum_replicate, smul_eq_mul] at hsup
    have hfp_le_one : ((@Fin.revPerm n).supportFinset)ᶜ.card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro a b ha hb
      rw [Finset.mem_compl] at ha hb
      rw [Equiv.Perm.mem_supportFinset_iff, not_not] at ha hb
      have ha' := congr_arg Fin.val ha
      have hb' := congr_arg Fin.val hb
      simp [Fin.revPerm_apply, Fin.rev] at ha' hb'
      exact Fin.ext (by omega)
    have hcard_eq : n = (@Fin.revPerm n).supportFinset.card + ((@Fin.revPerm n).supportFinset)ᶜ.card := by
      rw [Finset.card_add_card_compl]
      simp [Fintype.card_fin]
    obtain ⟨j, hj⟩ := heven
    rw [← hsup] at hcard_eq
    omega

end Fin
