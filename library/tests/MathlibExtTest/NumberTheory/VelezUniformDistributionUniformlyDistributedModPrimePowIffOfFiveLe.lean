/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimePowIffOfFiveLe
import Mathlib.Tactic.Ring

/-!
# Tests for uniform distribution modulo prime powers
-/

open MetaMathlibExt

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def seq (n : ℕ) : ℤ := n * 2 ^ n

private theorem seq_rec (n : ℕ) : seq (n + 2) = 4 * seq (n + 1) + -4 * seq n := by
  simp only [seq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add]
  ring

-- The repeated root 2 has order four modulo five.
private theorem seq_mod_five_sq : IsUniformlyDistributedMod seq 25 ∧ ¬ (5 : ℤ) ∣ 4 ∧
    recurrenceRestrictedPeriodMod seq 25 = 25 ∧
    recurrencePeriodMod seq 5 / 5 = orderOf ((4 : ZMod 5) * 2⁻¹) ∧
    recurrencePeriodMod seq 25 = 100 ∧ recurrencePeriodMod seq 5 / 5 ∣ 4 := by
  have h := uniformlyDistributedMod_prime_pow_iff_of_five_le seq_rec
    (p := 5) (e := 2) le_rfl le_rfl (by decide)
  have hu := h.1.mpr ⟨by decide, by unfold IsRegularMod seq; decide⟩
  obtain ⟨ha, hf, ho, hl, hd⟩ := h.2 hu
  refine ⟨hu, ha, hf, ho, ?_, hd⟩
  have he : recurrencePeriodMod seq 5 / 5 = 4 := by
    have hp : ((4 : ZMod 5) * 2⁻¹) ^ (recurrencePeriodMod seq 5 / 5) = 1 := by
      rw [ho, Int.cast_ofNat, pow_orderOf_eq_one]
    have hle := Nat.le_of_dvd (by decide : 0 < 5 - 1) hd
    have hgt := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 5 - 1)
    have hsmall : ∀ i : Fin 5, 0 < i.val → (2 : ZMod 5) ^ i.val = 1 →
        i.val = 4 := by decide
    have hr : (4 : ZMod 5) * 2⁻¹ = 2 := by
      rw [show (4 : ZMod 5) = 2 * 2 by decide, mul_inv_cancel_right₀ (by decide : (2 : ZMod 5) ≠ 0)]
    rw [hr] at hp
    exact hsmall ⟨_, Nat.lt_succ_of_le hle⟩ hgt hp
  rw [he] at hl
  exact hl

-- The stride shares a factor two with E = 4, but is not a multiple of E.
example (s : ℕ) (x : ℤ) : residueCount (fun n => seq (s + n * 6)) 25 50 x = 2 := by
  obtain ⟨hu, _, _, _, hl, _⟩ := seq_mod_five_sq
  have h := (uniformlyDistributed_subsequence_residueCount seq_rec (p := 5) (e := 2)
    (by decide) (by decide) hu (g := 6) (by decide) (by decide) s).1 x
  rw [show 5 ^ 2 = 25 by decide, hl] at h
  exact h

-- For the identity sequence any odd stride visits every residue modulo eight once.
example (s : ℕ) (x : ℤ) : residueCount (fun n => ((s + n * 3 : ℕ) : ℤ)) 8 8 x = 1 := by
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + -1 * n := by omega
  have hu := (uniformlyDistributedMod_two_pow_iff (w := fun n => n) hw (e := 3)
    (by decide) (by decide)).1.mpr (by unfold IsRegularMod; decide)
  have h := uniformlyDistributed_subsequence_residueCount (w := fun n => n) hw
    (p := 2) (e := 3) (by decide) (by decide) hu (g := 3) (by decide) (by decide) s
  have hx := h.1 x
  rw [h.2.2 rfl] at hx
  exact hx

-- The geometric solution has the same coefficients and fails regularity.
example : ¬ IsUniformlyDistributedMod (fun n => (2 : ℤ) ^ n) (5 ^ 3) := by
  have hw (n : ℕ) : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ (n + 1) + -4 * 2 ^ n := by
    ring
  intro hu
  have hr := ((uniformlyDistributedMod_prime_pow_iff_of_five_le
    (w := fun n => (2 : ℤ) ^ n) hw (p := 5) (e := 3) le_rfl (by decide) (by decide)).1.mp hu).2
  exact (by unfold IsRegularMod; decide : ¬ IsRegularMod (fun n => (2 : ℤ) ^ n) 5) hr

-- The Fibonacci recurrence is regular modulo seven, but seven does not divide five.
example : ¬ IsUniformlyDistributedMod (fun n => (Nat.fib n : ℤ)) (7 ^ 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hw (n : ℕ) : (Nat.fib (n + 2) : ℤ) = 1 * Nat.fib (n + 1) + 1 * Nat.fib n := by
    simp [Nat.fib_add_two, add_comm]
  intro hu
  have hd := ((uniformlyDistributedMod_prime_pow_iff_of_five_le
    (w := fun n => (Nat.fib n : ℤ)) hw (p := 7) (e := 2) (by decide) le_rfl
    (by decide)).1.mp hu).1
  exact (by decide : ¬ (7 : ℤ) ∣ 1 ^ 2 + 4 * 1) hd
