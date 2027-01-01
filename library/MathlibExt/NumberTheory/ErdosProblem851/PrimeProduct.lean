/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Euler products over the prime factors of a bounded integer -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset

private theorem one_le_factor {p : ℕ} (hp : p.Prime) : 1 ≤ (p : ℝ) / (p - 1 : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem large_product {s : Finset ℕ} {Y : ℕ} (hY : 0 < Y) (hc : s.card ≤ Y)
    (hs : ∀ p ∈ s, Y < p) : ∏ p ∈ s, ((p : ℝ) / (p - 1 : ℝ)) ≤ Real.exp 1 := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ ∏ _p ∈ s, Real.exp (1 / (Y : ℝ)) := by
      apply prod_le_prod₀
      · intro p hp
        have h : (Y : ℝ) + 1 ≤ p := by exact_mod_cast hs p hp
        exact div_nonneg (by positivity) (by linarith)
      · intro p hp
        have h : (Y : ℝ) + 1 ≤ p := by exact_mod_cast hs p hp
        have hpos : 0 < (p : ℝ) - 1 := by linarith
        calc
          _ = 1 / (p - 1 : ℝ) + 1 := by field_simp; ring
          _ ≤ 1 / (Y : ℝ) + 1 := by gcongr; linarith
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (s.card / (Y : ℝ)) := by rw [prod_const, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hY').mpr (by exact_mod_cast hc))

/-- **Euler product over the primes dividing a bounded integer.** There is an absolute constant
$C>0$ such that, if $1\le n\le 2^Y$ and $Y\ge 2$, then
$\prod_{p\mid n} p/(p-1)\le C\log Y$, where the product runs over distinct primes. -/
public theorem prod_primeFactors_le_log : ∃ C : ℝ, 0 < C ∧ ∀ {n Y : ℕ}, n ≠ 0 → 2 ≤ Y →
    n ≤ 2 ^ Y → ∏ p ∈ n.primeFactors, ((p : ℝ) / (p - 1 : ℝ)) ≤ C * Real.log Y := by
  obtain ⟨C, hC, hM⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  refine ⟨C * Real.exp 1, by positivity, ?_⟩
  intro n Y hn hY hnY
  have hc : n.primeFactors.card ≤ Y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod fun _ hp ↦
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
      _ ≤ _ := hnY
  have hs : n.primeFactors.filter (· ≤ Y) ⊆ Nat.primesLE Y := by
    intro p hp
    obtain ⟨hm, hle⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hm⟩
  rw [← prod_filter_mul_prod_filter_not n.primeFactors (· ≤ Y)]
  calc
    _ ≤ (C * Real.log Y) * Real.exp 1 := by
      apply mul_le_mul _ _ (prod_nonneg fun p hp ↦ ?_) (by positivity)
      · exact (prod_le_prod_of_subset_of_one_le₀ hs
          (fun p hp ↦ zero_le_one.trans (one_le_factor (Nat.prime_of_mem_primesLE (hs hp))))
          (fun p hp _ ↦ one_le_factor (Nat.prime_of_mem_primesLE hp))).trans (hM Y hY)
      · exact large_product (by omega) ((card_filter_le ..).trans hc) fun p hp ↦
          lt_of_not_ge (mem_filter.mp hp).2
      · exact zero_le_one.trans (one_le_factor (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
    _ = _ := by ring

end MathlibExt.NumberTheory.Romanoff
