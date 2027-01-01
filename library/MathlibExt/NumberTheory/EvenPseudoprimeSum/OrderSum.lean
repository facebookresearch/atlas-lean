/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.OddOrders
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic sum for each order

The product of the primes with a fixed positive order `l` in a
finite set divides `2 ^ l - 1`. Taking logarithms bounds their
contribution to the sum weighted by the order allowance.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

/-- For primes where two has fixed positive order `l`, the sum
of the logarithms over any finite set of these primes is bounded
by `0.7 * l`. -/
theorem order_logs {l : ℕ} (hl : 0 < l) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ orderOf (2 : ZMod p) = l) :
    (∑ p ∈ s, log p) ≤ 0.7 * l := by
  have ht : 1 < (2 : ℕ) ^ l := one_lt_pow₀ (by decide) hl.ne'
  have hd : (∏ p ∈ s, p) ∣ 2 ^ l - 1 := by
    apply prod_primes_dvd _ (fun p h => (hs p h).1.prime)
    intro p hp
    obtain ⟨h, he⟩ := hs p hp
    have hmod := (order_dvd_iff h.one_lt).mp (dvd_of_eq he)
    exact (Nat.modEq_iff_dvd' ht.le).mp (by
      change 1 % p = 2 ^ l % p
      rw [hmod, Nat.mod_eq_of_lt h.one_lt])
  have hle : (∏ p ∈ s, p) ≤ 2 ^ l := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  have hp (p) (h : p ∈ s) : (0 : ℝ) < p := by exact_mod_cast (hs p h).1.pos
  rw [← log_prod (s := s) (f := fun p => (p : ℝ)) (fun p h => (hp p h).ne')]
  have he : (∏ p ∈ s, (p : ℝ)) ≤ 2 ^ l := by
    rw [← Nat.cast_prod]
    exact_mod_cast hle
  refine (log_le_log (prod_pos hp) he).trans ?_
  rw [log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity)

/-- The sum of `log p` times the order allowance over any finite
set of allowed primes is at most `(384 + 550) * 0.7`. -/
theorem order_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Allowed p) :
    (∑ p ∈ s, log p * errorTerm (orderOf (2 : ZMod p))) ≤ (384 + 550) * 0.7 := by
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have ho (l) (h : l ∈ s.image f) : Odd l := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact (hs p hp).odd
  rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun p h => mem_image_of_mem f h)]
  calc
    _ ≤ ∑ l ∈ s.image f, (l : ℝ) * errorTerm l * 0.7 := by
      apply sum_le_sum
      intro l hl
      let t := s.filter fun p => f p = l
      have h := order_logs (ho l hl).pos t fun p hp =>
        ⟨(hs p (mem_filter.mp hp).1).prime, (mem_filter.mp hp).2⟩
      calc
        _ = (∑ p ∈ t, log p) * errorTerm l := by
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          exact congrArg (fun x => log p * errorTerm x) (mem_filter.mp hp).2
        _ ≤ _ := (mul_le_mul_of_nonneg_right h (error_nonneg l)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (odd_bound _ ho) (by norm_num)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
