/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.SquarefreeMass

/-!
# Reciprocal mass on multiples of a common divisor

If every denominator is covered by a product `q * d`, the reciprocal mass on some such
fiber is large relative to `1 / d`. For squarefree divisors the cost of the cover depends
only on the reciprocal sum of the allowed primes.
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem sum_inv_le_sum_fibers {H D : Finset ℕ} {q : ℕ}
    (hcover : ∀ n ∈ H, ∃ d ∈ D, q * d ∣ n) :
    (∑ n ∈ H, (n : ℝ)⁻¹) ≤ ∑ d ∈ D, ∑ n ∈ H with q * d ∣ n, (n : ℝ)⁻¹ := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨d, hd, hdn⟩ := hcover n hn
  calc
    (n : ℝ)⁻¹ = (if q * d ∣ n then (n : ℝ)⁻¹ else 0) := by simp [hdn]
    _ ≤ _ := Finset.single_le_sum (f := fun e ↦ if q * e ∣ n then (n : ℝ)⁻¹ else 0)
      (fun e _ ↦ by split <;> positivity) hd

/-- Suppose the products `q * d` with `d ∈ D` cover `H` by divisibility, all `d ∈ D` are
squarefree with prime support contained in `P`, and `A ≥ 0`. If the reciprocal sum of `H`
exceeds `A * exp (∑ p ∈ P, 1 / p)`, some `q * d` divides a subfamily of mass above `A / d`. -/
public theorem exists_divisor_with_large_fiber {H D P : Finset ℕ} {q : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hsq : ∀ d ∈ D, Squarefree d) (hP : ∀ d ∈ D, d.primeFactors ⊆ P)
    (hcover : ∀ n ∈ H, ∃ d ∈ D, q * d ∣ n)
    (hmass : A * Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) < ∑ n ∈ H, (n : ℝ)⁻¹) :
    ∃ d ∈ D, A / d < ∑ n ∈ H with q * d ∣ n, (n : ℝ)⁻¹ := by
  have hcost : (∑ d ∈ D, (d : ℝ)⁻¹) ≤ Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) := by
    simpa using pow_mul_sum_inv_le_exp_prime_mass (z := 1) le_rfl hsq
      (fun d _ ↦ Nat.zero_le d.primeFactors.card) hP
  apply Finset.exists_lt_of_sum_lt
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  exact ((mul_le_mul_of_nonneg_left hcost hA).trans_lt hmass).trans_le
    (sum_inv_le_sum_fibers hcover)

private theorem exists_prime_subproduct {n q r : ℕ} {P : Finset ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hd : q ∣ n) (hr : r ≤ ((P ∩ n.primeFactors).erase q).card) :
    ∃ s ∈ P.powersetCard r, q * (∏ p ∈ s, p) ∣ n := by
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq hr
  have hs' : s ⊆ P ∩ n.primeFactors := hs.trans (Finset.erase_subset _ _)
  have hqs : q ∉ s := fun h ↦ Finset.notMem_erase _ _ (hs h)
  have hsub : insert q s ⊆ n.primeFactors := Finset.insert_subset
    (Nat.mem_primeFactors.mpr ⟨hq, hd, hn⟩) (hs'.trans Finset.inter_subset_right)
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨hs'.trans Finset.inter_subset_left, hsize⟩, ?_⟩
  rw [← Finset.prod_insert (f := fun p : ℕ ↦ p) hqs]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)

/-- Suppose each nonzero denominator in `H` is a multiple of the prime `q` and has at least
`r` other prime factors in `P`, where all elements of `P` are primes in `[a,b]`. If `A ≥ 0`
and the reciprocal sum of `H` exceeds `A * exp (∑ p ∈ P, 1 / p)`, then some squarefree `d`
in `[a^r,b^r]` supported on exactly `r` primes of `P` has `q*d`-fiber of mass above `A / d`. -/
public theorem exists_large_fiber_on_prime_band {H P : Finset ℕ} {a b q r : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : q.Prime) (hP : ∀ p ∈ P, p.Prime ∧ a ≤ p ∧ p ≤ b)
    (hH : ∀ n ∈ H, n ≠ 0 ∧ q ∣ n ∧ r ≤ ((P ∩ n.primeFactors).erase q).card)
    (hmass : A * Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) < ∑ n ∈ H, (n : ℝ)⁻¹) :
    ∃ d : ℕ, Squarefree d ∧ d.primeFactors ⊆ P ∧ d.primeFactors.card = r ∧
      a ^ r ≤ d ∧ d ≤ b ^ r ∧ A / d < ∑ n ∈ H with q * d ∣ n, (n : ℝ)⁻¹ := by
  let D := (P.powersetCard r).image (fun s ↦ ∏ p ∈ s, p)
  have hstruct (d : ℕ) (hd : d ∈ D) : Squarefree d ∧ d.primeFactors ⊆ P ∧
      d.primeFactors.card = r ∧ a ^ r ≤ d ∧ d ≤ b ^ r := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
    have hpr := Nat.primeFactors_prod (fun p hp ↦ (hP p (hsub hp)).1)
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
    rw [hpr] at hsq ⊢
    refine ⟨hsq, hsub, hc, ?_, ?_⟩
    · simpa only [Finset.prod_const, hc] using
        (Finset.prod_le_prod (s := s) fun p hp ↦ (hP p (hsub hp)).2.1)
    · simpa only [Finset.prod_const, hc] using
        (Finset.prod_le_prod (s := s) fun p hp ↦ (hP p (hsub hp)).2.2)
  have hcov (n : ℕ) (hn : n ∈ H) : ∃ d ∈ D, q * d ∣ n := by
    obtain ⟨hn₀, hd, hr⟩ := hH n hn
    obtain ⟨s, hs, hdn⟩ := exists_prime_subproduct hn₀ hq hd hr
    exact ⟨_, Finset.mem_image.mpr ⟨s, hs, rfl⟩, hdn⟩
  obtain ⟨d, hd, hf⟩ := exists_divisor_with_large_fiber hA (fun d hd ↦ (hstruct d hd).1)
    (fun d hd ↦ (hstruct d hd).2.1) hcov hmass
  obtain ⟨hsq, hsub, hc, hl, hu⟩ := hstruct d hd
  exact ⟨d, hsq, hsub, hc, hl, hu, hf⟩

end MathlibExt.NumberTheory.CrootUnitFractions
