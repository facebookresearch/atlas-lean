/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
# A prime - power test for decay of multiplicative functions

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=123),
  April 2018 draft, Theorem 9.2, p. 123.
-/

open Finset Filter
open scoped Topology

namespace ArithmeticFunction

private abbrev primary (n p : ℕ) := p ^ n.factorization p

private theorem primary_props {n p : ℕ} (hp : p ∈ n.primeFactors) :
    IsPrimePow (primary n p) ∧ p ≤ primary n p := by
  have e : n.factorization p ≠ 0 := by rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  exact ⟨(Nat.prime_of_mem_primeFactors hp).isPrimePow.pow e, Nat.le_self_pow e p⟩

private theorem large_factor {n L : ℕ} (hL : 1 ≤ L) (hn : L ^ L < n) :
    ∃ p ∈ n.primeFactors, L ≤ primary n p := by
  by_contra! hf
  have hs : n.primeFactors ⊆ range L := fun p hp ↦ mem_range.mpr
    (lt_of_le_of_lt (primary_props hp).2 (hf p hp))
  have hc := card_le_card hs
  rw [card_range] at hc
  have hprod : n ≤ L ^ n.primeFactors.card := by
    calc n = ∏ p ∈ n.primeFactors, primary n p := Nat.prod_primeFactors_pow_factorization (by omega)
         _ ≤ ∏ _p ∈ n.primeFactors, L := Finset.prod_le_prod (fun p hp ↦ (hf p hp).le)
         _ = _ := by simp
  exact (not_le_of_gt hn) (hprod.trans (Nat.pow_le_pow_right hL hc))

-- All products with the distinguished large primary factor deleted have a common bound.
private theorem bound_rest (f : ArithmeticFunction ℂ) {B : ℕ}
    (hB : ∀ q ≥ B, IsPrimePow q → ‖f q‖ < 1) : ∃ D : ℝ, 0 < D ∧
    ∀ n (s : Finset ℕ), s ⊆ n.primeFactors → (∏ p ∈ s, ‖f (primary n p)‖) ≤ D := by
  let C := 1 + ∑ j ∈ range B, ‖f j‖
  have hC : 1 ≤ C := by
    dsimp [C]; exact le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ norm_nonneg _))
  refine ⟨C ^ B, by positivity, ?_⟩
  intro n s hs
  have factor (p : ℕ) (hp : p ∈ s) : ‖f (primary n p)‖ ≤ if p < B then C else 1 := by
    obtain ⟨hprime, hbase⟩ := primary_props (hs hp)
    by_cases hbig : B ≤ primary n p
    · have hb := (hB _ hbig hprime).le
      split_ifs <;> linarith
    · rw [ite_eq_left (show p < B by omega)]
      have hh := single_le_sum (f := fun j ↦ ‖f j‖) (fun j _ ↦ norm_nonneg _) (mem_range.mpr
        (show primary n p < B by omega))
      dsimp [C]; linarith
  have cardBound : (s.filter (· < B)).card ≤ B := by
    have hs' : s.filter (· < B) ⊆ range B := fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hs'
  calc _ ≤ ∏ p ∈ s, if p < B then C else 1 := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) factor
       _ = C ^ (s.filter (· < B)).card := by rw [prod_ite]; simp
       _ ≤ _ := pow_le_pow_right₀ hC cardBound

/-- **Prime-power criterion for decay of a multiplicative function.** If the values of a
complex multiplicative arithmetic function tend uniformly to zero along the prime powers,
then they tend to zero along all positive integers. The cutoff for $p^a$ is independent of
both $p$ and $a$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=123),
April 2018 draft, Theorem 9.2, p. 123. -/
public theorem IsMultiplicative.tendsto_zero_of_prime_powers {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ q ≥ L, IsPrimePow q → ‖f q‖ < ε) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := h 1 zero_lt_one
  obtain ⟨D, hD, hr⟩ := bound_rest f hB
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨L, hL⟩ := h (ε / D) (div_pos hε hD)
  filter_upwards [eventually_gt_atTop ((L + 1) ^ (L + 1))] with n hn
  obtain ⟨p, hp, hbig⟩ := large_factor (Nat.le_add_left 1 L) hn
  have hsmall := hL _ (by omega : L ≤ primary n p) (primary_props hp).1
  have he := hr n (n.primeFactors.erase p) (erase_subset ..)
  rw [dist_zero_right, hf.multiplicative_factorization f (by omega : n ≠ 0), Finsupp.prod,
    Nat.support_factorization, norm_prod]
  rw [← mul_prod_erase _ (fun q ↦ ‖f (primary n q)‖) hp]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_lt ((lt_div_iff₀ hD).mp hsmall)

end ArithmeticFunction
