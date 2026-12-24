/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModThreePowIff

/-! # Tests for uniform distribution modulo powers of three -/

open MetaMathlibExt

example {e : ℕ} (he : 2 ≤ e) : IsUniformlyDistributedMod (fun n => (n : ℤ)) (3 ^ e) := by
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + (-1) * (n : ℤ) := by
    push_cast
    ring
  apply (uniformlyDistributedMod_three_pow_iff hw he (by norm_num)).1.mpr
  norm_num [IsRegularMod, Int.ModEq]

example {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
    (hb : ¬ (3 : ℤ) ∣ b) (hu : IsUniformlyDistributedMod w (3 ^ e)) :
    (3 : ℤ) ∣ a ^ 2 + 4 * b ∧ ¬ a ^ 2 + 4 * b ≡ 6 [ZMOD 9] ∧ IsRegularMod w 3 ∧
      ¬ (3 : ℤ) ∣ a ∧ recurrenceRestrictedPeriodMod w (3 ^ e) = 3 ^ e ∧
      recurrencePeriodMod w 3 / 3 = orderOf ((a : ZMod 3) * (2 : ZMod 3)⁻¹) ∧
      recurrencePeriodMod w (3 ^ e) = 3 ^ e * (recurrencePeriodMod w 3 / 3) ∧
      recurrencePeriodMod w 3 / 3 ∣ 2 := by
  have h := uniformlyDistributedMod_three_pow_iff hw he hb
  obtain ⟨hD, h9, hr⟩ := h.1.mp hu
  exact ⟨hD, h9, hr, h.2 hu⟩

example {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {e : ℕ} (he : 2 ≤ e)
    (hb : ¬ (3 : ℤ) ∣ b) (h9 : a ^ 2 + 4 * b ≡ 6 [ZMOD 9]) :
    ¬ IsUniformlyDistributedMod w (3 ^ e) := by
  intro hu
  exact ((uniformlyDistributedMod_three_pow_iff hw he hb).1.mp hu).2.1 h9

private def alternatingIndex (n : ℕ) : ℤ := (-1) ^ n * n

private theorem alternatingIndex_recurrence (n : ℕ) :
    alternatingIndex (n + 2) = (-2) * alternatingIndex (n + 1) + (-1) * alternatingIndex n := by
  simp only [alternatingIndex, pow_add, pow_one]
  push_cast
  ring

example {e : ℕ} (he : 2 ≤ e) :
    IsUniformlyDistributedMod alternatingIndex (3 ^ e) ∧
      recurrenceRestrictedPeriodMod alternatingIndex (3 ^ e) = 3 ^ e ∧
      recurrencePeriodMod alternatingIndex (3 ^ e) = 3 ^ e * 2 := by
  have h := uniformlyDistributedMod_three_pow_iff alternatingIndex_recurrence he (by norm_num)
  have hu := h.1.mpr (by norm_num [alternatingIndex, IsRegularMod, Int.ModEq])
  have hp := h.2 hu
  have hr : ((-2 : ℤ) : ZMod 3) * (2 : ZMod 3)⁻¹ = 2 := by
    have ha : ((-2 : ℤ) : ZMod 3) = 1 := by decide
    rw [ha, one_mul]
    apply inv_eq_of_mul_eq_one_left
    decide
  have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hE : recurrencePeriodMod alternatingIndex 3 / 3 = 2 := by
    rw [hp.2.2.1, hr, ho]
  exact ⟨hu, hp.2.1, by simpa only [hE] using hp.2.2.2.1⟩

example {e : ℕ} (he : 2 ≤ e) : ¬ IsUniformlyDistributedMod (fun _ => (1 : ℤ)) (3 ^ e) := by
  have hw : ∀ _ : ℕ, (1 : ℤ) = 2 * 1 + (-1) * 1 := fun _ => by norm_num
  intro hu
  have hr := (uniformlyDistributedMod_three_pow_iff hw he (by norm_num)).1.mp hu |>.2.2
  norm_num [IsRegularMod] at hr

example {e : ℕ} (he : 2 ≤ e) :
    recurrenceRestrictedPeriodMod (fun n => (n : ℤ)) (3 ^ e) = 3 ^ e ∧
      recurrencePeriodMod (fun n => (n : ℤ)) (3 ^ e) = 3 ^ e ∧
      recurrencePeriodMod (fun n => (n : ℤ)) 3 / 3 = 1 := by
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + (-1) * (n : ℤ) := by
    push_cast
    ring
  have h := uniformlyDistributedMod_three_pow_iff hw he (by norm_num)
  have hu := h.1.mpr (by norm_num [IsRegularMod, Int.ModEq])
  have hp := h.2 hu
  have hroot : ((2 : ℤ) : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  have hE : recurrencePeriodMod (fun n => (n : ℤ)) 3 / 3 = 1 := by
    rw [hp.2.2.1, hroot, orderOf_one]
  exact ⟨hp.2.1, by simpa only [hE, mul_one] using hp.2.2.2.1, hE⟩
