/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlmostPrimesBetweenSquares
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing the three-almost-prime problem to explicit interval estimates

The finite range is covered by the wheel and dyadic estimates. We prove the reduction
to two large-interval sieve estimates, including the loss from repeated prime factors.

## References

* [Peter J. Campbell, *On the Existence of Integers with at Most 3 Prime Factors Between
  Every Pair of Consecutive Squares* (Theorem 1.1 and §§3–4)][campbell2026squares].
-/

namespace Nat.SquareInterval

open Finset Real

open scoped ArithmeticFunction.Omega

/-- Integers in `(n², X]` with all prime divisors at least the eighth root of `X`. -/
@[expose] public def sifted (n X : ℕ) : Finset ℕ :=
  (Ioc (n ^ 2) X).filter fun m => ∀ p ∈ m.primeFactors, X ≤ p ^ 8

/-- Primes in the range `[X^(1/8), X^(100/317))`, with the upper cut in logarithmic form. -/
@[expose] public noncomputable def middle (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter fun p => p.Prime ∧ X ≤ p ^ 8 ∧ 317 * Real.log p < 100 * Real.log X

private noncomputable def charge (X m p : ℕ) : ℝ :=
  if p ∣ m then 100 * Real.log X - 317 * Real.log p else 0

private lemma charge_nonneg {X p : ℕ} (m : ℕ) (hp : p ∈ middle X) : 0 ≤ charge X m p := by
  unfold charge
  split
  · exact sub_nonneg.mpr (mem_filter.mp hp).2.2.2.le
  · exact le_rfl

-- A repeated middle prime is the only obstruction to charging each such prime just once.
private lemma charge_bound {n X m : ℕ} (hm : m ∈ sifted n X)
    (hs : ∀ p ∈ middle X, ¬ p ^ 2 ∣ m) (ho : 4 ≤ Ω m) :
    83 * Real.log X ≤ ∑ p ∈ middle X, charge X m p := by
  obtain ⟨hi, hr⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  have hm0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hl)
  have hx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    ((Nat.zero_le _ |>.trans_lt hl).trans_le hu).ne'))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0) : (0 : ℝ) < m)
    (Nat.cast_le.mpr hu)
  let f (p : ℕ) := (m.factorization p : ℝ) * (100 * Real.log X - 317 * Real.log p)
  have hsum : (∑ p ∈ m.primeFactors, f p) = (Ω m : ℝ) * (100 * Real.log X) -
      317 * Real.log m := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Real.log_nat_eq_sum_factorization m]
    simp only [Finsupp.sum, support_factorization, Nat.cast_sum, sum_mul, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by
      unfold f
      ring
  calc
    _ ≤ ∑ p ∈ m.primeFactors, f p := by
      rw [hsum]
      have h4 : (4 : ℝ) ≤ Ω m := by exact_mod_cast ho
      linarith [mul_le_mul_of_nonneg_right h4 hx]
    _ ≤ ∑ p ∈ m.primeFactors, if p ∈ middle X then charge X m p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      split_ifs with h
      · have he : m.factorization p ≤ 1 := by
          by_contra! he
          exact hs p h ((hprime.pow_dvd_iff_le_factorization hm0).mpr he)
        have hpos := charge_nonneg m h
        rw [charge, ite_eq_left hd] at hpos ⊢
        exact mul_le_of_le_one_left hpos (by exact_mod_cast he)
      · have he : 100 * Real.log X ≤ 317 * Real.log p := by
          by_contra! he
          exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,
            (le_of_mem_primeFactors hp).trans hu⟩, hprime, hr p hp, he⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr he)
    _ ≤ _ := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        fun _ hp _ => charge_nonneg m hp

private lemma scale {n X : ℕ} (hN : 10 ^ 31 < n ^ 2)
    (hX : n ^ 2 ≤ X) (htu : X < (n + 1) ^ 2) :
    ∃ b : ℕ, 4095 ≤ b ∧ (b + 1) ^ 4 ≤ n ∧ 40 * Real.log X ≤ b := by
  let k := n.sqrt.sqrt
  have hk : k ^ 4 ≤ n := by
    have h : k ^ 2 ≤ n.sqrt := by simpa only [sq] using Nat.sqrt_le n.sqrt
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (Nat.pow_le_pow_left h 2).trans (by simpa only [sq] using Nat.sqrt_le n)
  have hl : n < (k + 1) ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n.sqrt) 2)
  have hlarge : 4096 ≤ k := by
    by_contra! hc
    have hle : n ≤ 4096 ^ 4 := hl.le.trans (Nat.pow_le_pow_left hc 4)
    exact hN.not_ge ((Nat.pow_le_pow_left hle 2).trans (by decide))
  refine ⟨k - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)], ?_⟩
  have hx : X ≤ (k + 1) ^ 8 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul]
    exact htu.le.trans (Nat.pow_le_pow_left hl 2)
  have hx0 : 0 < X := lt_of_le_of_lt (Nat.zero_le _) (hN.trans_le hX)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hx0 : (0 : ℝ) < X) (Nat.cast_le.mpr hx)
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] at hlog
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have haux := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k + 1) / 4096 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at haux
  have hconst : Real.log 4096 ≤ 12 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hk' : (4096 : ℝ) ≤ k := by exact_mod_cast hlarge
  norm_num at hlog
  linarith

private lemma middle_range {n X b p : ℕ} (hb : 4095 ≤ b) (hbn : (b + 1) ^ 4 ≤ n)
    (hx : n ^ 2 ≤ X) (hu : X < (n + 1) ^ 2) (hp : p ∈ middle X) :
    p ∈ Ioc b (n / b) := by
  obtain ⟨hi, hpr, hcut, hlog⟩ := mem_filter.mp hp
  have hpx := (mem_Icc.mp hi).2
  have hx0 := hpr.pos.trans_le hpx
  refine mem_Ioc.mpr ⟨?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    rw [show 8 = 4 * 2 by rfl, pow_mul]
    exact (Nat.pow_le_pow_left hbn 2).trans (hx.trans hcut)
  have hc : p ^ 3 < X := by
    by_contra! h
    have he := Real.log_le_log (Nat.cast_pos.mpr hx0 : (0 : ℝ) < X) (Nat.cast_le.mpr h)
    rw [Nat.cast_pow, Real.log_pow] at he
    norm_num at he
    linarith [hpr.log_pos]
  have h₁ : 2 * b ^ 3 ≤ n := by
    calc
      _ ≤ b * b ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ 4 := by ring
      _ ≤ (b + 1) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := hbn
  have hn : 3 ≤ n := (show 3 ≤ 2 * 4095 ^ 3 by decide).trans
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb 3)).trans h₁)
  have h₂ : p ^ 3 ≤ 2 * n ^ 2 := by nlinarith
  rw [Nat.le_div_iff_mul_le (by omega : 0 < b)]
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  linarith only [Nat.mul_le_mul_right (b ^ 3) h₂, Nat.mul_le_mul_left (n ^ 2) h₁]

private noncomputable def repeated (n X : ℕ) : Finset ℕ :=
  (middle X).biUnion fun p => (sifted n X).filter (p ^ 2 ∣ ·)

-- The available gap between the two sieve estimates permits an elementary bound with
-- all integer moduli in place of primes. No estimate for the prime-counting function is needed.
private lemma repeated_bound {n X : ℕ} (hN : 10 ^ 31 < n ^ 2)
    (hx : n ^ 2 ≤ X) (hu : X < (n + 1) ^ 2) :
    83 * Real.log X * #(repeated n X) ≤ 7 * (n : ℝ) := by
  obtain ⟨b, hb, hbn, hlog⟩ := scale hN hx hu
  have hb0 : 0 < b := by omega
  have ht : b ≤ n / b := by
    rw [Nat.le_div_iff_mul_le hb0, ← sq]
    exact (Nat.pow_le_pow_left (Nat.le_succ b) 2).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos b) (by decide : 2 ≤ 4)).trans hbn)
  let f (p : ℕ) := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (p ^ 2 ∣ ·)
  have hsub : repeated n X ⊆ (Ioc b (n / b)).biUnion f := by
    intro m hm
    obtain ⟨p, hp, hmp⟩ := mem_biUnion.mp hm
    obtain ⟨hm', hd⟩ := mem_filter.mp hmp
    obtain ⟨hl, hle⟩ := mem_Ioc.mp (mem_filter.mp hm').1
    exact mem_biUnion.mpr ⟨p, middle_range hb hbn hx hu hp,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by nlinarith⟩, hd⟩⟩
  have hcard : #(repeated n X) ≤ 2 * n / b + n / b := by
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    exact (Nat.le_add_right _ _).trans (sum_card_sq_dvd_le hb0 ht)
  have hbound : b * #(repeated n X) ≤ 3 * n := by
    linarith only [Nat.mul_le_mul_left b hcard, Nat.mul_div_le (2 * n) b, Nat.mul_div_le n b]
  have hbound' : (b : ℝ) * #(repeated n X) ≤ 3 * (n : ℝ) := by exact_mod_cast hbound
  linarith only [hbound', Nat.cast_nonneg (α := ℝ) n,
    mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) #(repeated n X))]

-- Sum the pointwise lower bound over the square-free-in-the-middle part and switch
-- the order of summation to obtain a sum of cardinalities of sifted multiples.
private lemma weighted_lower {n X : ℕ} (hN : 10 ^ 31 < n ^ 2)
    (hx : n ^ 2 ≤ X) (hu : X < (n + 1) ^ 2) (ho : ∀ m ∈ sifted n X, 4 ≤ Ω m) :
    83 * Real.log X * #(sifted n X) ≤ 7 * (n : ℝ) +
      ∑ p ∈ middle X, (100 * Real.log X - 317 * Real.log p) *
        #{m ∈ sifted n X | p ∣ m} := by
  let T := sifted n X \ repeated n X
  have hsub : repeated n X ⊆ sifted n X := by
    intro m hm
    obtain ⟨p, _, he⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp he).1
  have hcard : #(sifted n X) = #T + #(repeated n X) := (card_sdiff_add_card_eq_card hsub).symm
  have hw : 83 * Real.log X * #T ≤
      ∑ m ∈ sifted n X, ∑ p ∈ middle X, charge X m p := by
    calc
      _ = ∑ _ ∈ T, 83 * Real.log X := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ T, ∑ p ∈ middle X, charge X m p := by
        apply sum_le_sum
        intro m h
        obtain ⟨hm, hn⟩ := mem_sdiff.mp h
        exact charge_bound hm (fun p hp hd => hn
          (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hm, hd⟩⟩)) (ho m hm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun m _ _ =>
        sum_nonneg fun _ hp => charge_nonneg m hp
  rw [hcard, Nat.cast_add, mul_add, add_comm]
  refine _root_.add_le_add (repeated_bound hN hx hu) (hw.trans_eq ?_)
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **Conditional reduction of the three-almost-prime theorem.** Assume the indicated
two estimates on the sifted integers in `(n², n² + 2n - 1]`
for `n² > 10³¹`. Then every open interval between consecutive positive squares contains
an integer having at most three prime factors, counted with multiplicity. The sieve bounds
are (4.10) and (4.11) weakened by rounding, after multiplication by `300 log X`.

Source: [P. J. Campbell, *On the Existence of Integers with at Most 3 Prime Factors Between
Every Pair of Consecutive Squares* (Theorem 1.1, §§2–4)][campbell2026squares]. -/
public theorem exists_isAtMostAlmostPrime_three_of_bounds
    (lower : ∀ n : ℕ, 10 ^ 31 < n ^ 2 →
      let X : ℕ := n ^ 2 + 2 * n - 1
      628 * (n : ℝ) < 83 * Real.log X * #(sifted n X))
    (upper : ∀ n : ℕ, 10 ^ 31 < n ^ 2 →
      let X : ℕ := n ^ 2 + 2 * n - 1
      ∑ p ∈ middle X, (100 * Real.log X - 317 * Real.log p) *
        #{m ∈ sifted n X | p ∣ m} ≤ 621 * (n : ℝ))
    (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ IsAtMostAlmostPrime 3 m := by
  rcases le_or_gt (n ^ 2) (10 ^ 31) with hN | hN
  · apply exists_isAtMostAlmostPrime_three_of_lt n hn
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hN.trans_lt (by decide))
  let X : ℕ := n ^ 2 + 2 * n - 1
  have hx : n ^ 2 ≤ X := by unfold X; omega
  have hu : X < (n + 1) ^ 2 := by
    unfold X
    exact (Nat.sub_le _ _).trans_lt (by nlinarith)
  by_contra! hall
  have ho : ∀ m ∈ sifted n X, 4 ≤ Ω m := by
    intro m hm
    obtain ⟨hl, ht⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    by_contra! he
    exact hall m hl (ht.trans_lt hu) ⟨(Nat.zero_le _ |>.trans_lt hl).ne', by omega⟩
  have hw := (weighted_lower hN hx hu ho).trans (add_le_add_right (upper n hN) _)
  exact (lower n hN).not_ge (hw.trans (by linarith))

end Nat.SquareInterval
