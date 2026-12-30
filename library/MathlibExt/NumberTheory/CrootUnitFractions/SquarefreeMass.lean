/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field

/-!
# Reciprocal mass of squarefree integers with many prime factors

Weighting each prime factor by a parameter bounds the reciprocal mass of a finite
squarefree family in terms of its prime support, without a size restriction on its elements.
In particular the estimate applies after division by a common factor, as needed in
[E. S. Croot III, *On a coloring conjecture about unit fractions* (Lemma 3 and
§6, (6.3))][croot2003unitfractions].
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- If `H` consists of squarefree integers with at least `k` prime factors, all in `P`, then
its reciprocal sum, multiplied by `z ^ k` for `z ≥ 1`, is at most the exponential of
`z` times the reciprocal sum of `P`. -/
public theorem pow_mul_sum_inv_le_exp_prime_mass {H P : Finset ℕ} {k : ℕ} {z : ℝ}
    (hz : 1 ≤ z) (hsq : ∀ n ∈ H, Squarefree n) (hk : ∀ n ∈ H, k ≤ n.primeFactors.card)
    (hP : ∀ n ∈ H, n.primeFactors ⊆ P) :
    z ^ k * (∑ n ∈ H, (n : ℝ)⁻¹) ≤ Real.exp (z * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
  calc
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, (z * (p : ℝ)⁻¹) := by
      apply Finset.sum_le_sum_of_injOn Nat.primeFactors
      · intro a ha b hb hab
        simpa [Nat.prod_primeFactors_of_squarefree (hsq a ha),
          Nat.prod_primeFactors_of_squarefree (hsq b hb)] using
          congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) hab
      · simpa only [Finset.image_subset_iff, Finset.mem_powerset] using hP
      · intro n hn
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (hsq n hn)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (hk n hn)) (by positivity)
      · exact fun s _ _ ↦ Finset.prod_nonneg fun p _ ↦ mul_nonneg hz₀ (by positivity)
    _ = ∏ p ∈ P, (1 + z * (p : ℝ)⁻¹) := (Finset.prod_one_add P).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun p _ ↦ by positivity)
      fun p _ ↦ (add_comm (1 : ℝ) _).le.trans (Real.add_one_le_exp (z * (p : ℝ)⁻¹))

/-- If every member of a squarefree family has at least `k` distinct prime factors, all in `P`,
and the reciprocal mass of the family is at least `μ > 0`, then the reciprocal mass of `P`
is at least `(k + log μ) / exp 1`. -/
public theorem card_add_log_mass_le_exp_one_mul_prime_mass {H P : Finset ℕ} {k : ℕ} {μ : ℝ}
    (hμ : 0 < μ) (hmass : μ ≤ ∑ n ∈ H, (n : ℝ)⁻¹) (hsq : ∀ n ∈ H, Squarefree n)
    (hk : ∀ n ∈ H, k ≤ n.primeFactors.card) (hP : ∀ n ∈ H, n.primeFactors ⊆ P) :
    (k : ℝ) + Real.log μ ≤ Real.exp 1 * ∑ p ∈ P, (p : ℝ)⁻¹ := by
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_log hμ, ← mul_one (k : ℝ), Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    (pow_mul_sum_inv_le_exp_prime_mass (Real.one_le_exp (by norm_num)) hsq hk hP)

private theorem sum_inv_image_div {H : Finset ℕ} {m : ℕ} (hd : ∀ n ∈ H, m ∣ n) :
    (∑ u ∈ H.image (· / m), (u : ℝ)⁻¹) = m * ∑ n ∈ H, (n : ℝ)⁻¹ := by
  have hinj : Set.InjOn (· / m) (H : Set ℕ) := by
    intro a ha b hb hab
    calc
      a = a / m * m := (Nat.div_mul_cancel (hd a ha)).symm
      _ = b / m * m := congrArg (· * m) hab
      _ = b := Nat.div_mul_cancel (hd b hb)
  rw [Finset.sum_image hinj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [Nat.cast_div_charZero (hd n hn), inv_div, div_eq_mul_inv]

/-- For a squarefree family `H` of multiples of `m` with prime support contained in `P`,
assume `m` times the reciprocal sum of `H` is at least `μ > 0`. If each denominator has
at least `k` more distinct prime factors than `m`, then `k + log μ ≤ e * ∑ p ∈ P, 1/p`. -/
public theorem card_add_log_fiber_mass_le {H P : Finset ℕ} {m k : ℕ} {μ : ℝ}
    (hμ : 0 < μ) (hmass : μ ≤ m * ∑ n ∈ H, (n : ℝ)⁻¹)
    (hsq : ∀ n ∈ H, Squarefree n) (hd : ∀ n ∈ H, m ∣ n)
    (hk : ∀ n ∈ H, k + m.primeFactors.card ≤ n.primeFactors.card)
    (hP : ∀ n ∈ H, n.primeFactors ⊆ P) :
    (k : ℝ) + Real.log μ ≤ Real.exp 1 * ∑ p ∈ P, (p : ℝ)⁻¹ := by
  rw [← sum_inv_image_div hd] at hmass
  apply card_add_log_mass_le_exp_one_mul_prime_mass hμ hmass
  · intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact (hsq n hn).squarefree_of_dvd (Nat.div_dvd_of_dvd (hd n hn))
  · intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    have hprod := Nat.div_mul_cancel (hd n hn)
    have hnz : n / m * m ≠ 0 := hprod.trans_ne (hsq n hn).ne_zero
    have hcard := Finset.card_union_le (n / m).primeFactors m.primeFactors
    rw [← Nat.primeFactors_mul (mul_ne_zero_iff.mp hnz).1 (mul_ne_zero_iff.mp hnz).2,
      hprod] at hcard
    exact Nat.le_of_add_le_add_right ((hk n hn).trans hcard)
  · intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hd n hn)) (hsq n hn).ne_zero).trans
      (hP n hn)

end MathlibExt.NumberTheory.CrootUnitFractions
