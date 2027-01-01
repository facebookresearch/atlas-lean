/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClusters.ResidueExpansion
public import MathlibExt.NumberTheory.PrimeClusters.TruncatedProducts
public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.AbundantPseudoperfect.ProductClasses
import Mathlib.Tactic

/-!
# Summing the errors from squared sieve weights

The two subsets of primes have product at most `R` each. The forced primes therefore have
product at most `R²`, even when the remaining constraints on the two subsets are dropped.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

/-- The moduli `W * m` where `m ≤ R²` is the product of the members of a subset of `P`. -/
@[expose] public def sieveModuli (P : Finset ℕ) (W R : ℕ) : Finset ℕ :=
  (shortSubsets P (R ^ 2)).image fun d ↦ W * ∏ p ∈ d, p

/-- If `P` consists of primes and `s, t ⊆ P` each have product at most `R`, then every
subset of `s ∪ t` has product at most `R²`. -/
public lemma short_union_subsets {P s t : Finset ℕ} {R : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : s ∈ shortSubsets P R) (ht : t ∈ shortSubsets P R) :
    (s ∪ t).powerset ⊆ shortSubsets P (R ^ 2) := by
  obtain ⟨hs,hs'⟩ := mem_filter.mp hs
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  have hu := union_subset (mem_powerset.mp hs) (mem_powerset.mp ht)
  intro d hd
  have hdu := mem_powerset.mp hd
  refine mem_filter.mpr ⟨mem_powerset.mpr (hdu.trans hu), ?_⟩
  calc
    _ ≤ ∏ p ∈ s ∪ t, p := prod_le_prod_of_subset_of_one_le hdu
      (fun p h _ ↦ (hp p (hu h)).one_le)
    _ ≤ (∏ p ∈ s ∪ t, p) * ∏ p ∈ s ∩ t, p :=
      Nat.le_mul_of_pos_right _ (prod_pos fun p h ↦ (hp p
        (mem_powerset.mp hs (mem_inter.mp h).1)).pos)
    _ = (∏ p ∈ s, p) * ∏ p ∈ t, p := prod_union_inter
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul hs' ht'

private noncomputable def cost (C : ℝ) (d : Finset ℕ) (p : ℕ) (a b : Prop) : ℝ := by
  classical
  exact if p ∈ d then C else if a ∨ b then C / p else 1

private lemma cost_nonneg {C : ℝ} (hc : 0 ≤ C) (d : Finset ℕ) (p : ℕ) (a b : Prop) :
    0 ≤ cost C d p a b := by
  unfold cost
  split_ifs <;> positivity

private lemma extend_support {P s t : Finset ℕ} {W R : ℕ} {δ : ℕ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : s ∈ shortSubsets P R) (ht : t ∈ shortSubsets P R)
    (hd : ∀ q ∈ sieveModuli P W R, 0 ≤ δ q) :
    expansionBound (s ∪ t) W C δ ≤
      ∑ d ∈ shortSubsets P (R ^ 2), (∏ p ∈ P, cost C d p (p ∈ s) (p ∈ t)) *
        δ (W * ∏ p ∈ d, p) := by
  have hu := union_subset (mem_powerset.mp (mem_filter.mp hs).1)
    (mem_powerset.mp (mem_filter.mp ht).1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (short_union_subsets hp hs ht)
    (fun d h _ ↦ mul_nonneg (prod_nonneg fun p _ ↦ cost_nonneg hc d p _ _)
      (hd _ (mem_image_of_mem _ h))))
  refine le_of_eq (sum_congr rfl fun d h ↦ ?_)
  congr 1
  rw [← prod_subset hu]
  · refine prod_congr rfl fun p h ↦ ?_
    simp [cost,mem_union.mp h]
  · intro p _ h'
    simp [cost, show p ∉ d from fun hd ↦ h' (mem_powerset.mp h hd),
      show ¬(p ∈ s ∨ p ∈ t) from fun h ↦ h' (mem_union.mpr h)]

private lemma cost_sum {P d : Finset ℕ} (hd : d ⊆ P) {C : ℝ} (hc : 0 ≤ C) :
    ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, ∏ p ∈ P, cost C d p (p ∈ s) (p ∈ t) ≤
      (4 * C) ^ d.card * Real.exp (3 * C * ∑ p ∈ P, 1 / (p : ℝ)) := by
  rw [powerset_pair_prod, mul_sum, Real.exp_sum]
  have he : (4 * C) ^ d.card = ∏ p ∈ P, if p ∈ d then 4 * C else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hd, prod_const]
  rw [he, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun p _ ↦ add_nonneg (cost_nonneg hc d p _ _)
    (add_nonneg (add_nonneg (cost_nonneg hc d p _ _) (cost_nonneg hc d p _ _))
      (cost_nonneg hc d p _ _))) ?_
  intro p _
  by_cases h : p ∈ d
  · simp only [cost, h, ↓reduceIte]
    refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right
      (show 0 ≤ 4 * C by positivity) (Real.one_le_exp (by positivity)))
  simp only [cost,h, ↓reduceIte, or_self, true_or, or_true, one_mul]
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

private lemma divisor_power {W : ℕ} (hW : 0 < W) {d : Finset ℕ}
    (hp : ∀ p ∈ d, Nat.Prime p) (C : ℕ) :
    (4 * (C : ℝ)) ^ d.card ≤
      ((W * ∏ p ∈ d, p).divisors.card : ℝ) ^ (4 * C) := by
  let n := W * ∏ p ∈ d, p
  have hn : n ≠ 0 := (mul_pos hW (prod_pos fun p h ↦ (hp p h).pos)).ne'
  have hd : d ⊆ n.primeFactors := by
    have h := Nat.primeFactors_mono (dvd_mul_left (∏ p ∈ d, p) W) hn
    rw [Nat.primeFactors_prod hp] at h
    exact h
  have hcard : 2 ^ d.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn]
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card hd)) ?_
    rw [← prod_const]
    refine prod_le_prod fun p h ↦ ?_
    exact Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors h))
  have h : (4 * C) ^ d.card ≤ n.divisors.card ^ (4 * C) := by
    calc
      _ ≤ (2 ^ (4 * C)) ^ d.card := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2 ^ d.card) ^ (4 * C) := by rw [← pow_mul, mul_comm (4 * C), pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hcard _
  exact_mod_cast h

private lemma prod_inj {W R : ℕ} (hW : 0 < W) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun d ↦ W * ∏ p ∈ d, p) ↑(shortSubsets P (R ^ 2)) := by
  intro s hs t ht he
  exact AbundantPseudoperfect.prod_injective hp (mem_powerset.mp (mem_filter.mp hs).1)
    (mem_powerset.mp (mem_filter.mp ht).1) (Nat.eq_of_mul_eq_mul_left hW he)

private lemma cost_total {P d : Finset ℕ} {W R : ℕ} (hW : 0 < W) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : d ⊆ P) (C : ℕ) :
    (∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R,
      ∏ p ∈ P, cost C d p (p ∈ s) (p ∈ t)) ≤
      Real.exp (3 * C * ∑ p ∈ P, 1 / (p : ℝ)) *
        ((W * ∏ p ∈ d, p).divisors.card : ℝ) ^ (4 * C) := by
  have hs : shortSubsets P R ⊆ P.powerset := filter_subset _ _
  have hx (s t : Finset ℕ) : 0 ≤ ∏ p ∈ P, cost C d p (p ∈ s) (p ∈ t) :=
    prod_nonneg fun _ _ ↦ cost_nonneg (by positivity) _ _ _ _
  refine le_trans (sum_le_sum fun s _ ↦ sum_le_sum_of_subset_of_nonneg hs (fun t _ _ ↦ hx s t)) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun s _ _ ↦ sum_nonneg
    (fun t _ ↦ hx s t))) ?_
  refine (cost_sum hd (Nat.cast_nonneg C)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (divisor_power hW (fun p h ↦ hp p (hd h)) C) (Real.exp_pos _).le

/-- Suppose `W > 0`, `P` consists of primes and `δ` is nonnegative on `sieveModuli P W R`.
The total error of the squared subset sum is bounded by a divisor-weighted discrepancy
over the possible moduli times an Euler factor. Only the primes forced into the modulus
cost a full factor `4 C`. -/
public theorem expansion_sum {P : Finset ℕ} {W R : ℕ} {δ : ℕ → ℝ} (C : ℕ) (hW : 0 < W)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ q ∈ sieveModuli P W R, 0 ≤ δ q) :
    ∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R, expansionBound (s ∪ t) W C δ ≤
      Real.exp (3 * C * ∑ p ∈ P, 1 / (p : ℝ)) *
        ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (4 * C) * δ q := by
  refine le_trans (sum_le_sum fun s hs ↦ sum_le_sum fun t ht ↦
    extend_support (Nat.cast_nonneg C) hp hs ht hd) ?_
  rw [sieveModuli, sum_image (prod_inj hW hp), mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun d h ↦ ?_
  simp_rw [← sum_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_total hW hp (mem_powerset.mp (mem_filter.mp h).1) C)
    (hd _ (mem_image_of_mem _ h))

end MathlibExt.NumberTheory.PrimeClusters
