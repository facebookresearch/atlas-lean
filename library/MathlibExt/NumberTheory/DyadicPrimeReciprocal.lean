/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A dyadic bound for the logarithmically weighted sum of reciprocal primes

The argument starts above a cutoff `b`. The primes larger than `b` do not divide `b!`.
Each doubling contributes at most the logarithm of a central binomial coefficient to the
new part of the factorization. Only the final conversion from floors costs an error term.
-/

namespace Nat.SquareInterval

open Finset

private noncomputable def mass (s : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ s, (m.factorization p : ℝ) * Real.log p

private lemma mass_le (s : Finset ℕ) (m : ℕ) : mass s m ≤ Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  unfold mass
  apply le_trans (b := ∑ p ∈ s ∪ m.factorization.support,
    (m.factorization p : ℝ) * Real.log p)
  · exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  · exact le_of_eq (sum_subset subset_union_right fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]).symm

private lemma mass_mul (s : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mass s (m * n) = mass s m + mass s n := by
  simp only [mass, factorization_mul hm.ne' hn.ne', Finsupp.add_apply, Nat.cast_add, add_mul,
    sum_add_distrib]

private lemma factorial_mass (s : Finset ℕ) {b : ℕ} (hb : ∀ p ∈ s, p.Prime ∧ b < p) (j : ℕ) :
    mass s (b * 2 ^ j).factorial ≤ (b * 2 ^ j : ℕ) * (j : ℝ) * Real.log 2 := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul]
    suffices mass s b.factorial = 0 from this.le
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpr, hlt⟩ := hb p hp
    rw [factorization_eq_zero_of_not_dvd (mt hpr.dvd_factorial.mp hlt.not_ge), Nat.cast_zero,
      zero_mul]
  | succ j ih =>
    let m := b * 2 ^ j
    have he : b * 2 ^ (j + 1) = m + m := by unfold m; ring
    rw [he, ← Nat.add_choose_mul_factorial_mul_factorial m m]
    have hpos := Nat.choose_pos (show m ≤ m + m by omega)
    rw [mass_mul s (Nat.mul_pos hpos (factorial_pos m)) (factorial_pos m),
      mass_mul s hpos (factorial_pos m)]
    have hbe := (mass_le s ((m + m).choose m)).trans
      (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (Nat.choose_le_two_pow _ _)))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hbe
    change mass s m.factorial ≤ (m : ℝ) * j * Real.log 2 at ih
    rw [Nat.cast_add, Nat.cast_succ]
    rw [Nat.cast_add] at hbe
    linarith

/-- The sum of `log p / (p log 2)` over the primes in `(b, b * 2^j]` is at most
`j + 2`, uniformly in the positive integer cutoff `b`. -/
public theorem dyadic_prime_reciprocal {b : ℕ} (hb : 0 < b) (j : ℕ) :
    (∑ p ∈ primesLE (b * 2 ^ j) \ primesLE b,
      Real.log p / ((p : ℝ) * Real.log 2)) ≤ j + (2 : ℝ) := by
  let N := b * 2 ^ j
  let s := primesLE N \ primesLE b
  have hs : ∀ p ∈ s, p.Prime ∧ b < p := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    have h := prime_of_mem_primesLE hp
    exact ⟨h, lt_of_not_ge fun hle => hn (mem_primesLE.mpr ⟨hle, h⟩)⟩
  have hN : (0 : ℝ) < N := by unfold N; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ : (∑ p ∈ s, Real.log p) ≤ 2 * Real.log 2 * N := by
    have h := Chebyshev.theta_le_log4_mul_x hN.le
    exact (sum_le_sum_of_subset_of_nonneg (show s ⊆ primesLE N from sdiff_subset)
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (by
        rw [← Chebyshev.theta_eq_sum_primesLE_log]
        rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h)
  apply le_of_mul_le_mul_left _ (mul_pos hN h2)
  rw [Finset.mul_sum]
  apply le_trans (b := mass s N.factorial + ∑ p ∈ s, Real.log p)
  · unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpr := (hs p hp).1
    have hd : N / p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial hpr (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa only [pow_one] using (single_le_sum (f := fun i => N / p ^ i)
        (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
    have hle : (N : ℝ) ≤ p * ((N.factorial.factorization p : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N hpr.pos).le.trans
        (Nat.mul_le_mul_left p (Nat.add_le_add_right hd 1))
    have hpp : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hpp h2)]
    linarith only [mul_le_mul_of_nonneg_right hle (mul_pos h2 hpr.log_pos).le]
  · have h : mass s N.factorial ≤ (N : ℝ) * j * Real.log 2 := factorial_mass s hs j
    linarith

/-- For a list of upper rates on successive doublings, the cost charges one unit at
that block's largest remaining rate, plus two units at the largest rate overall.
`t` is a lower bound imposed on the rates when continuing from a later block. -/
@[expose] public def dyadicCost (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => 2 * t
  | i + 1, t => dyadicCost r i (max t (r i)) + max t (r i)

/-- If `p * f p` is at most `(q + i) * r i` on each dyadic block of primes
`2^(q+i) < p ≤ 2^(q+i+1)`, the total of `f` over the first `j` blocks is at most
`dyadicCost r j 0`. -/
public theorem sum_le_dyadicCost (q j : ℕ) (r f : ℕ → ℕ)
    (h : ∀ i p : ℕ, p.Prime → 2 ^ (q + i) < p → p ≤ 2 ^ (q + i + 1) →
      p * f p ≤ (q + i) * r i) :
    (∑ p ∈ primesLE (2 ^ (q + j)) \ primesLE (2 ^ q), f p) ≤ dyadicCost r j 0 := by
  let s (i : ℕ) := primesLE (2 ^ (q + i)) \ primesLE (2 ^ q)
  let w (p : ℕ) := Real.log p / ((p : ℝ) * Real.log 2)
  have hw (i : ℕ) : (∑ p ∈ s i, w p) ≤ (i : ℝ) + 2 := by
    simpa only [s, w, pow_add] using dyadic_prime_reciprocal (b := 2 ^ q) (by positivity) i
  have aux (i t : ℕ) : (∑ p ∈ s i, (f p : ℝ)) + t * ((i : ℝ) + 2 - ∑ p ∈ s i, w p) ≤
      (dyadicCost r i t : ℝ) := by
    induction i generalizing t with
    | zero => simp [s, dyadicCost, mul_comm]
    | succ i ih =>
      let u := max t (r i)
      have htu : (t : ℝ) ≤ u := by exact_mod_cast (le_max_left t (r i))
      have hsub : s i ⊆ s (i + 1) := sdiff_subset_sdiff
        (primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))) (by rfl)
      have hdiff : (∑ p ∈ s (i + 1) \ s i, (f p : ℝ)) ≤
          (u : ℝ) * ∑ p ∈ s (i + 1) \ s i, w p := by
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
        obtain ⟨hp, hnotq⟩ := mem_sdiff.mp hp
        obtain ⟨hle, hpr⟩ := mem_primesLE.mp hp
        have hlt : 2 ^ (q + i) < p := lt_of_not_ge fun he =>
          hnot (mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨he, hpr⟩, hnotq⟩)
        have hpf : (p : ℝ) * f p ≤ ((q + i : ℕ) : ℝ) * u := by
          exact_mod_cast (h i p hpr hlt (by simpa only [← add_assoc] using hle)).trans
            (Nat.mul_le_mul_left _ (le_max_right t (r i)))
        have hlog := Real.log_le_log (show (0 : ℝ) < ↑(2 ^ (q + i) : ℕ) by positivity)
          (Nat.cast_le.mpr hlt.le)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
        have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold w
        rw [← mul_div_assoc, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hpr.pos) htwo)]
        linarith only [mul_le_mul_of_nonneg_right hpf htwo.le,
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) u)]
      have he := mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr (hw (i + 1)))
      rw [dyadicCost, Nat.cast_add (dyadicCost r i (max t (r i)))]
      change _ ≤ (dyadicCost r i u : ℝ) + u
      have hf := sum_sdiff hsub (f := fun p => (f p : ℝ))
      have hg := congrArg ((u : ℝ) * ·) (sum_sdiff hsub (f := w))
      rw [Nat.cast_succ] at he ⊢
      linarith only [hdiff, he, hf, hg, ih u]
  have hem : (∑ p ∈ s j, (f p : ℝ)) ≤ (dyadicCost r j 0 : ℝ) := by
    simpa only [Nat.cast_zero, zero_mul, add_zero] using aux j 0
  exact_mod_cast hem

end Nat.SquareInterval
