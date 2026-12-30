/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.ReverseAssembly
import Mathlib.Tactic

/-!
# Passing from a prime block product to the original number

The contribution of the primes below a fixed cutoff is at most the
cutoff. For a positive integer with large enough prime reciprocal sum,
the remaining primes supply a pseudoperfect divisor. Multiplication by
the cofactor preserves distinctness and proper divisibility.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

/-- A positive multiple of a pseudoperfect number is pseudoperfect. -/
public theorem pseudoperfect_of_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : Nat.Pseudoperfect d) : Nat.Pseudoperfect n := by
  obtain ⟨hd0, s, hs, he⟩ := h
  have hc := Nat.div_pos (Nat.le_of_dvd hn hd) hd0
  refine ⟨hn, s.image (n / d * ·), ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := Nat.mem_properDivisors.mp (hs hv)
    apply Nat.mem_properDivisors.mpr
    exact ⟨(Nat.mul_dvd_mul_left (n / d) h₁).trans (dvd_of_eq (Nat.div_mul_cancel hd)),
      (Nat.mul_lt_mul_of_pos_left h₂ hc).trans_eq (Nat.div_mul_cancel hd)⟩
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h),
      ← Finset.mul_sum, he, Nat.div_mul_cancel hd]

/-- A positive integer is pseudoperfect if the sum of reciprocals of its
distinct prime factors is at least `u ^ 20 + 2` for some natural `u ≥ 2 ^ 20`. -/
public theorem pseudoperfect_of_reciprocals {n u : ℕ} (hn : 0 < n) (hu : 2 ^ 20 ≤ u)
    (hm : (u : ℝ) ^ 20 + 2 ≤ ∑ p ∈ n.primeFactors, (1 : ℝ) / p) :
    Nat.Pseudoperfect n := by
  let S := n.primeFactors.filter (fun p ↦ p < u ^ 20)
  let P := n.primeFactors.filter (fun p ↦ ¬ p < u ^ 20)
  have hP : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprime : ∀ p ∈ P, Nat.Prime p ∧ u ^ 20 ≤ p :=
    fun p h ↦ ⟨(Nat.mem_primeFactors.mp (hP h)).1, le_of_not_gt (Finset.mem_filter.mp h).2⟩
  have hsmall : (∑ p ∈ S, (1 : ℝ) / p) ≤ (u : ℝ) ^ 20 := by
    have hs : S ⊆ Finset.range (u ^ 20) :=
      fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    calc
      _ ≤ ∑ _p ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p h ↦ div_le_one_of_le₀ ?_ (by positivity)
        · exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.pos
      _ = (S.card : ℝ) := by simp
      _ ≤ (u : ℝ) ^ 20 := by
        have := Finset.card_le_card hs
        rw [Finset.card_range] at this
        exact_mod_cast this
  have hcost : (2 : ℝ) / u ≤ 1 := by
    have hu2 : 2 ≤ u := by omega
    exact div_le_one_of_le₀ (by exact_mod_cast hu2) (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p ↦ p < u ^ 20)] at hm
  change (u : ℝ) ^ 20 + 2 ≤ (∑ p ∈ S, (1 : ℝ) / p) + ∑ p ∈ P, (1 : ℝ) / p at hm
  obtain ⟨b, hd, hb⟩ := pseudoperfect_factor hu hprime (by linarith only [hm, hsmall, hcost])
  exact pseudoperfect_of_dvd hn (hd.trans ((Finset.prod_dvd_prod_of_subset _ _ _ hP).trans
    (Nat.prod_primeFactors_dvd n))) hb

end MathlibExt.NumberTheory.AbundantPseudoperfect
