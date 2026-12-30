/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite sets of permitted prime factors

Apply the finite Euler product to the reciprocal function. Summability
on the powers of each prime suffices. Thus a bound for the product
is equivalent to the same uniform bound for finite reciprocal sums
over positive integers supported on the specified primes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

variable {t : Finset ℕ}

private theorem prime_power_sum {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ => 1 / ((p ^ n : ℕ) : ℝ)) ((p : ℝ) / (p - 1)) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have a : 0 < (p : ℝ) := by linarith
  have b : (0 : ℝ) < p - 1 := by linarith
  have hs := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ h)
  have e : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / (p - 1) := by
    rw [← one_div, div_eq_div_iff (by linarith [inv_lt_one_of_one_lt₀ h] : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0)
      b.ne']
    field_simp
  simpa only [Nat.cast_pow, one_div, inv_pow, e] using hs

/-- For a finite set of primes, a real upper bound on the Euler product
at one is equivalent to the same bound on the reciprocal sums of all
finite sets of positive integers supported on these primes. Apply
`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum`. -/
theorem product_iff (ht : ∀ p ∈ t, Nat.Prime p) (B : ℝ) :
    (∏ p ∈ t, (p : ℝ) / (p - 1)) ≤ B ↔
      ∀ s : Finset ℕ, (∀ n ∈ s, n ∈ Nat.factoredNumbers t) →
        (∑ n ∈ s, 1 / (n : ℝ)) ≤ B := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n => (1 : ℝ) / n) (by simp)
    (fun {_ _} _ => by simp [mul_comm]) (fun {_} hp => by
      simpa [Real.norm_eq_abs] using (prime_power_sum hp).summable) t).2
  rw [filter_true_of_mem ht] at h
  have he := h.tsum_eq.trans (prod_congr rfl fun p hp => (prime_power_sum (ht p hp)).tsum_eq)
  rw [← he]
  constructor
  · intro hb s hs
    have hle := h.summable.sum_le_tsum (s.subtype (· ∈ Nat.factoredNumbers t))
      (fun _ _ => by positivity)
    rw [sum_subtype_eq_sum_filter (fun n : ℕ => 1 / (n : ℝ)), filter_true_of_mem hs] at hle
    exact hle.trans hb
  intro hb
  apply h.summable.tsum_le_of_sum_le
  intro s
  have hs := hb (s.image Subtype.val) (by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact i.property)
  rw [sum_image Subtype.val_injective.injOn] at hs
  exact hs

end MathlibExt.NumberTheory.EvenPseudoprimeSum
