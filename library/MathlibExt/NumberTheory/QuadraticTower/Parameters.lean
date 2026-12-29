/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Primes
public import MathlibExt.NumberTheory.QuadraticTower.Base

/-!
# Parameters for a tower with many splitting primes
-/

@[expose] public section

namespace NumberField.QuadraticTower.Internal

open Module Finset

private theorem constant_lt : (16 * Real.exp 2 / Real.pi) ^ 2 < (2 : ℝ) ^ 12 := by
  have he : Real.exp 2 < 8 := by
    have h := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  have hpi := Real.pi_gt_d2
  have h1 : 16 * Real.exp 2 / Real.pi < 64 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have h2 : 0 < 16 * Real.exp 2 / Real.pi := by positivity
  nlinarith

private theorem small_product {S : Finset ℕ} (h : ∀ p ∈ S, 100 * (Nat.log 2 p + 1) ≤ #S) :
    ∏ p ∈ S, p ≤ 2 ^ (#S / 100 * #S) := by
  have hp (p : ℕ) (hp : p ∈ S) : p ≤ 2 ^ (#S / 100) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
    exact h p hp
  exact (prod_le_prod hp).trans_eq (by rw [prod_const, ← pow_mul])

private theorem split_budget {s f t : ℕ} (ht : t = 14 + s ^ 2 / 45) (hf : 0 < f)
    (hs : f ≤ 2 ^ (s / 100 * s)) :
    (4 * Real.exp 2 * (2 * (2 * (f : ℝ))) / Real.pi) ^ 2 < (2 : ℝ) ^ t := by
  have hexp : 2 * (s / 100 * s) + 12 ≤ t := by
    have h1 : 100 * (s / 100) ≤ s := Nat.mul_div_le s 100
    have h2 : 2 * (s / 100 * s) ≤ s ^ 2 / 45 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      nlinarith
    omega
  have hf' : (f : ℝ) ≤ 2 ^ (s / 100 * s) := by exact_mod_cast hs
  calc
    _ = (16 * Real.exp 2 / Real.pi) ^ 2 * (f : ℝ) ^ 2 := by ring
    _ < 2 ^ 12 * (f : ℝ) ^ 2 := mul_lt_mul_of_pos_right constant_lt (by positivity)
    _ ≤ 2 ^ 12 * ((2 : ℝ) ^ (s / 100 * s)) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (2 * (s / 100 * s) + 12) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hexp

private theorem gs_budget {s t : ℕ} (hs : 100 ≤ s) (ht : t = 14 + s ^ 2 / 45) :
    4 * (7 * t + 8) < (s - 1) ^ 2 := by
  have h1 : 45 * (s ^ 2 / 45) ≤ s ^ 2 := Nat.mul_div_le _ _
  have h2 : s = s - 1 + 1 := by omega
  nlinarith

theorem tower_parameters :
    ∃ S T : Finset ℕ, S.Nonempty ∧ (∀ p ∈ S, p.Prime ∧ p % 8 = 1) ∧ Marked S T ∧
      4 * (7 * #T + 8) < (#S - 1) ^ 2 ∧
      (4 * Real.exp 2 * (2 * (2 * ((∏ p ∈ S, p : ℕ) : ℝ))) / Real.pi) ^ 2 < (2 : ℝ) ^ #T := by
  obtain ⟨S, hs, hp, hm⟩ := exists_many_small_primes_one_mod_eight 100
  let f := ∏ p ∈ S, p
  have hf : 0 < f := prod_pos fun p h => (hp p h).1.pos
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (q := 4 * f) (a := 1) (by omega)
    (Nat.coprime_one_left _)
  obtain ⟨T, hT, hc⟩ := hinf.exists_subset_card_eq (14 + #S ^ 2 / 45)
  refine ⟨S, T, card_pos.mp (by omega), hp, ?_, gs_budget hs hc,
      split_budget hc hf (small_product hm)⟩
  intro q hq
  obtain ⟨h₁, h₂⟩ := hT hq
  exact ⟨h₁, Nat.ModEq.of_mul_right f h₂, Nat.ModEq.of_mul_left 4 h₂⟩

end NumberField.QuadraticTower.Internal
