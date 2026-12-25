/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionSubsequence
import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff
import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModTwoPowIff
import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModThreePowIff
import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimePowIffOfFiveLe
import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Tests for Vélez's theorem on uniform distribution of recurrences
-/

namespace MathlibExtTest.NumberTheory.VelezUniformDistributionSubsequence

open MetaMathlibExt

private def weightedSeq (n : ℕ) : ℤ := n * 2 ^ n

private theorem weightedSeq_rec (n : ℕ) :
    weightedSeq (n + 2) = 4 * weightedSeq (n + 1) + -4 * weightedSeq n := by
  simp only [weightedSeq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add]
  ring

private theorem four_half_mod_five : (4 : ZMod 5) * (2 : ZMod 5)⁻¹ = 2 := by
  have h : (3 : ZMod 5) * 2 = 1 := by decide
  have h' : (4 : ZMod 5) * 3 = 2 := by decide
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [inv_eq_of_mul_eq_one_left h, h']

private theorem order_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

-- Prime power p = 5, e = 2 with nontrivial order E = 4.
example (s : ℕ) (x : ℤ) :
    residueCount (fun n => weightedSeq (s + n * 4)) 25 25 x = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow := uniformlyDistributedMod_prime_pow_iff_of_five_le weightedSeq_rec
    (p := 5) (e := 2) le_rfl le_rfl (by decide)
  have hud := hpow.1.mpr ⟨by decide, by unfold IsRegularMod weightedSeq; decide⟩
  have h := velez_uniformlyDistributed_subsequence weightedSeq_rec
    (p := 5) (e := 2) (by decide) (by decide) hud s
  have hE : recurrencePeriodMod weightedSeq (5 ^ 2) / 5 ^ 2 = 4 := by
    have ho := (h.2.1 (by decide)).2
    simpa [Int.cast_ofNat, four_half_mod_five, order_two_mod_five] using ho
  have hx := h.1 x
  rw [hE, show 5 ^ 2 = 25 by decide] at hx
  exact hx

-- Boundary exponent e = 1 at prime p = 5.
example (s : ℕ) :
    (∀ x : ℤ, residueCount (fun n => weightedSeq (s + n * 4)) 5 5 x = 1) ∧
      ¬ (5 : ℤ) ∣ 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp := uniformlyDistributedMod_prime_iff weightedSeq_rec (p := 5) (by decide)
  have hud := hp.1.mpr ⟨by decide, by unfold IsRegularMod weightedSeq; decide⟩
  have h := velez_uniformlyDistributed_subsequence weightedSeq_rec
    (p := 5) (e := 1) le_rfl (by decide) hud s
  obtain ⟨ha, ho⟩ := h.2.1 (by decide)
  have hE : recurrencePeriodMod weightedSeq (5 ^ 1) / 5 ^ 1 = 4 := by
    simpa [Int.cast_ofNat, four_half_mod_five, order_two_mod_five] using ho
  refine ⟨fun x => ?_, ha⟩
  have hx := h.1 x
  rw [hE, show 5 ^ 1 = 5 by decide] at hx
  exact hx

private def alternatingIndex (n : ℕ) : ℤ := (-1) ^ n * n

private theorem alternatingIndex_rec (n : ℕ) :
    alternatingIndex (n + 2) = -2 * alternatingIndex (n + 1) + -1 * alternatingIndex n := by
  simp only [alternatingIndex, pow_add, pow_one]
  push_cast
  ring

-- Prime p = 3, e = 2 with E = 2.
example (s : ℕ) :
    (∀ x : ℤ, residueCount (fun n => alternatingIndex (s + n * 2)) 9 9 x = 1) ∧
      ¬ (3 : ℤ) ∣ (-2 : ℤ) ∧
      recurrencePeriodMod alternatingIndex (3 ^ 2) / 3 ^ 2 = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 := uniformlyDistributedMod_three_pow_iff alternatingIndex_rec
    (e := 2) le_rfl (by decide)
  have hud := h3.1.mpr (by unfold IsRegularMod alternatingIndex; decide)
  have h := velez_uniformlyDistributed_subsequence alternatingIndex_rec
    (p := 3) (e := 2) (by decide) (by decide) hud s
  obtain ⟨ha, ho⟩ := h.2.1 le_rfl
  have hr : ((-2 : ℤ) : ZMod 3) * (2 : ZMod 3)⁻¹ = 2 := by
    have ha' : ((-2 : ℤ) : ZMod 3) = 1 := by decide
    rw [ha', one_mul]
    exact inv_eq_of_mul_eq_one_left (by decide)
  have hord : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hE : recurrencePeriodMod alternatingIndex (3 ^ 2) / 3 ^ 2 = 2 := by
    rw [ho, hr, hord]
  refine ⟨fun x => ?_, ha, hE⟩
  have hx := h.1 x
  rw [hE, show 3 ^ 2 = 9 by decide] at hx
  exact hx

private def twoPowParams : LucasSequenceParams := ⟨2, -3, by decide⟩

-- Prime p = 2, e = 3 with E = 1.
example (s : ℕ) :
    (∀ x : ℤ, residueCount (fun n => lucasU twoPowParams (s + n)) 8 8 x = 1) ∧
      recurrencePeriodMod (lucasU twoPowParams) (2 ^ 3) / 2 ^ 3 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hw (n : ℕ) : lucasU twoPowParams (n + 2) =
      2 * lucasU twoPowParams (n + 1) + 3 * lucasU twoPowParams n := by
    simpa [twoPowParams, sub_eq_add_neg] using lucasU_add_two twoPowParams n
  have h2 := uniformlyDistributedMod_two_pow_iff hw (e := 3) (by decide) (by decide)
  have hud := h2.1.mpr ⟨by decide, by decide, by decide, by decide, by
    change ¬ (2 : ℤ) ∣ lucasU twoPowParams 0 * lucasU twoPowParams 2 -
      lucasU twoPowParams 1 ^ 2
    decide⟩
  have h := velez_uniformlyDistributed_subsequence hw
    (p := 2) (e := 3) (by decide) (by decide) hud s
  have hE : recurrencePeriodMod (lucasU twoPowParams) (2 ^ 3) / 2 ^ 3 = 1 := h.2.2 rfl
  refine ⟨fun x => ?_, hE⟩
  have hE8 : recurrencePeriodMod (lucasU twoPowParams) 8 / 8 = 1 := hE
  have hx : residueCount (fun n => lucasU twoPowParams (s + n *
      (recurrencePeriodMod (lucasU twoPowParams) 8 / 8))) 8 8 x = 1 := h.1 x
  simpa only [hE8, mul_one] using hx

-- Prime p = 2, boundary exponent e = 1 with E = 1.
example (s : ℕ) (x : ℤ) :
    residueCount (fun n => ((s + n : ℕ) : ℤ)) 2 2 x = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + (-1) * (n : ℤ) := by
    push_cast
    ring
  have h2 := uniformlyDistributedMod_prime_iff hw (p := 2) (by decide)
  have hud := h2.1.mpr ⟨by decide, by unfold IsRegularMod; decide⟩
  have h := velez_uniformlyDistributed_subsequence hw
    (p := 2) (e := 1) le_rfl (by decide) hud s
  have hE : recurrencePeriodMod (fun n : ℕ => (n : ℤ)) 2 / 2 = 1 := h.2.2 rfl
  have hx : residueCount (fun n => ((s + n *
      (recurrencePeriodMod (fun n : ℕ => (n : ℤ)) 2 / 2) : ℕ) : ℤ)) 2 2 x = 1 := h.1 x
  simpa only [hE, mul_one] using hx

end MathlibExtTest.NumberTheory.VelezUniformDistributionSubsequence
