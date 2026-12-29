/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-!
# Positivity after Möbius inversion

If the divisor sums of a real sequence `F` eventually differ from `cn` by at most
`A √n` for fixed real `A` and `c > 0`, then `F(n)` is eventually positive. Only squarefree
divisors contribute to Möbius inversion. Their count controls both the error and a lower
bound for the totient.
-/

open Finset Real Filter ArithmeticFunction

namespace MetaMathlibExt.Somer

private def subsets (n : ℕ) := 2 ^ n.primeFactors.card

private lemma totient_bound (n : ℕ) : n ≤ n.totient * subsets n := by
  have hprod : ∏ p ∈ n.primeFactors, p ≤ ∏ p ∈ n.primeFactors, 2 * (p - 1) := by
    apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [prod_mul_distrib, prod_const] at hprod
  have h := Nat.mul_le_mul_left n.totient hprod
  rw [Nat.totient_mul_prod_primeFactors, ← mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right h
  exact prod_pos fun p hp ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt

private lemma subsets_growth {n : ℕ} (hn : 0 < n) : subsets n ^ 8 ≤ 256 ^ 256 * n := by
  have hs : (n.primeFactors.filter (· < 256)).card ≤ 256 := by
    simpa using card_le_card (s := n.primeFactors.filter (· < 256)) (t := range 256)
      (fun _ h ↦ mem_range.mpr (mem_filter.mp h).2)
  have hprod : (∏ _p ∈ n.primeFactors, (256 : ℕ)) ≤
      ∏ p ∈ n.primeFactors, (if p < 256 then 256 else 1) * p := by
    apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    split <;> omega
  rw [prod_const, prod_mul_distrib, prod_ite (fun _ ↦ 256) (fun _ ↦ 1), prod_const,
    prod_const, one_pow, mul_one] at hprod
  unfold subsets
  rw [← pow_mul, mul_comm, pow_mul, show (2 : ℕ) ^ 8 = 256 by norm_num]
  exact hprod.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

private lemma inverted_bound {G : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 0 < n → |∑ d ∈ n.divisors, G d| ≤ A * √(n : ℝ))
    {n : ℕ} (hn : 0 < n) : |G n| ≤ subsets n * (A * √(n : ℝ)) := by
  let H (m : ℕ) := ∑ d ∈ m.divisors, G d
  have hi := (sum_eq_iff_sum_mul_moebius_eq (f := G) (g := H)).mp (fun _ _ ↦ rfl) n hn
  rw [← hi, Nat.sum_divisorsAntidiagonal (fun i j ↦ (moebius i : ℝ) * H j)]
  have hzero (i : ℕ) (_ : i ∈ n.divisors) (hni : i ∉ n.divisors.filter Squarefree) :
      (moebius i : ℝ) * H (n / i) = 0 := by
    have hns : ¬Squarefree i := fun hs ↦ hni (mem_filter.mpr ⟨by assumption, hs⟩)
    rw [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_mul]
  rw [← sum_subset (filter_subset Squarefree n.divisors) hzero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i) (hi : i ∈ n.divisors.filter Squarefree) :
      |(moebius i : ℝ) * H (n / i)| ≤ A * √(n : ℝ) := by
    have hd := (mem_filter.mp hi).1
    have hn' := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((h _ hn').trans ?_)
    · exact_mod_cast (abs_moebius_le_one (n := i))
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self n i)) hA
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  have hcard := Nat.sum_divisors_filter_squarefree hn.ne' (f := fun _ ↦ (1 : ℕ))
  rw [Nat.factors_eq] at hcard
  simp only [sum_const, smul_eq_mul, mul_one, card_powerset, List.toFinset_coe,
    Nat.toFinset_factors] at hcard
  rw [nsmul_eq_mul, hcard]
  exact le_rfl

private lemma error_lt_main {c A : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (subsets n : ℝ) * (A * √(n : ℝ)) < n.totient * c := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (A ^ 4 * 256 ^ 256 / c ^ 4))] with n hn hbig
  have hn' : 0 < (n : ℝ) := by positivity
  have hs : 0 < (subsets n : ℝ) := by unfold subsets; positivity
  have hf : (subsets n : ℝ) ^ 8 ≤ 256 ^ 256 * (n : ℝ) := by exact_mod_cast subsets_growth hn
  have htot : (n : ℝ) ≤ (n.totient : ℝ) * subsets n := by exact_mod_cast totient_bound n
  have hb : A ^ 4 * 256 ^ 256 < (n : ℝ) * c ^ 4 := (div_lt_iff₀ (by positivity)).mp hbig
  have hstep : A * (subsets n : ℝ) ^ 2 < √(n : ℝ) * c := by
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    calc
      _ = A ^ 4 * (subsets n : ℝ) ^ 8 := by ring
      _ ≤ A ^ 4 * (256 ^ 256 * (n : ℝ)) := by gcongr
      _ < ((n : ℝ) * c ^ 4) * n := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hb hn'
      _ = _ := by
        rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (√(n : ℝ)) 2 2, sq_sqrt hn'.le]
        ring
  apply lt_of_mul_lt_mul_right _ hs.le
  calc
    _ = A * (subsets n : ℝ) ^ 2 * √(n : ℝ) := by ring
    _ < √(n : ℝ) * c * √(n : ℝ) := mul_lt_mul_of_pos_right hstep (sqrt_pos_of_pos hn')
    _ = (n : ℝ) * c := by rw [mul_right_comm, ← sq, sq_sqrt hn'.le]
    _ ≤ _ := by rw [mul_right_comm (n.totient : ℝ)]; exact mul_le_mul_of_nonneg_right htot hc.le

/-- For a real sequence `F` and real constants `c > 0` and `A`, suppose the sum of
`F` over the divisors of `n` differs from `cn` by at most `A √n` for all sufficiently
large `n`. Then `F(n) > 0` for all sufficiently large `n`. -/
public theorem eventually_pos_of_divisor_sum (F : ℕ → ℝ) {c A : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, |(∑ d ∈ n.divisors, F d) - n * c| ≤ A * √(n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 0 < F n := by
  let G (d : ℕ) := F d - d.totient * c
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let B := |A| + ∑ i ∈ range N, |∑ d ∈ i.divisors, G d|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hG (n : ℕ) (hn : 0 < n) : |∑ d ∈ n.divisors, G d| ≤ B * √(n : ℝ) := by
    by_cases hle : N ≤ n
    · have ht : ∑ i ∈ n.divisors, (i.totient : ℝ) = n := by exact_mod_cast Nat.sum_totient n
      unfold G
      rw [sum_sub_distrib, ← sum_mul, ht]
      exact (hN n hle).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _))) (sqrt_nonneg _))
    · have hs : |∑ d ∈ n.divisors, G d| ≤ B := by
        refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
        exact single_le_sum (f := fun i : ℕ ↦ |∑ d ∈ i.divisors, G d|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (not_le.mp hle))
      exact hs.trans (le_mul_of_one_le_right hB (one_le_sqrt.mpr (by exact_mod_cast hn)))
  filter_upwards [error_lt_main (A := B) hc, eventually_gt_atTop (0 : ℕ)] with n hlt hn
  have hsmall := (abs_lt.mp ((inverted_bound hB hG hn).trans_lt hlt)).1
  unfold G at hsmall
  linarith

end MetaMathlibExt.Somer
