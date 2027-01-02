/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Santos's expansion of a product of binomial coefficients

We expand a binomial coefficient at a doubled argument, use Chu–Vandermonde to expand the
product, and collect the coefficients in the binomial basis.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9.
-/

namespace MetaMathlibExt

open Finset

/-- Chu–Vandermonde over `range`: for complex $x$, $y$ and natural $n$,
$\binom{x+y}{n} = \sum_{i=0}^{n} \binom{x}{i} \binom{y}{n-i}$. -/
private lemma add_choose_eq_sum_range (x y : ℂ) (n : ℕ) :
    Ring.choose (x + y) n = ∑ i ∈ range (n + 1), Ring.choose x i * Ring.choose y (n - i) := by
  rw [Ring.add_choose_eq n (Commute.all x y), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma weighted_vandermonde (u v : ℂ) (b j : ℕ) (hj : j ≤ b) :
    (∑ a ∈ range (b + 1), (a.choose j : ℂ) * Ring.choose u a * Ring.choose v (b - a)) =
      Ring.choose u j * Ring.choose (u + v - j) (b - j) := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ b + 1)]
  have hz : (∑ a ∈ range j, (a.choose j : ℂ) * Ring.choose u a * Ring.choose v (b - a)) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp ha)]
    simp
  rw [hz, zero_add, sum_Ico_eq_sum_range]
  rw [show b + 1 - j = b - j + 1 by omega]
  rw [show u + v - j = (u - j) + v by ring, add_choose_eq_sum_range (u - j) v (b - j), mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  have h := Ring.choose_smul_choose u (n := j + r) (k := j) (by omega)
  rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
  rw [h, show b - (j + r) = b - j - r by omega]
  ring
private lemma shifted_product (p b : ℕ) (t v : ℂ) :
    (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
      Ring.choose (t + a) (p + b)) =
        Ring.choose t p * Ring.choose (t + b - v) b := by
  have he (a : ℕ) : Ring.choose (t + a) (p + b) =
      ∑ j ∈ range (p + b + 1), (a.choose j : ℂ) * Ring.choose t (p + b - j) := by
    rw [add_comm t (a : ℂ), add_choose_eq_sum_range (a : ℂ) t (p + b)]
    simp [Ring.choose_natCast]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  have hzero (j : ℕ) (hj : b < j) :
      (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
        ((a.choose j : ℂ) * Ring.choose t (p + b - j))) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp ha; omega)]
    simp
  rw [← sum_subset (range_mono (by omega : b + 1 ≤ p + b + 1)) (by
    intro j hj hjb
    apply hzero
    have := mem_range.mp hj
    have : ¬ j < b + 1 := fun h => hjb (mem_range.mpr h)
    omega)]
  rw [show t + b - v = ((p + b : ℕ) - v) + (t - p) by push_cast; ring,
    add_choose_eq_sum_range ((p + b : ℕ) - v) (t - p) b, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs : (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
      ((a.choose j : ℂ) * Ring.choose t (p + b - j))) =
      Ring.choose t (p + b - j) *
        (∑ a ∈ range (b + 1), (a.choose j : ℂ) * Ring.choose ((p + b : ℕ) - v) a *
          Ring.choose v (b - a)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hs, weighted_vandermonde _ _ b j hj']
  rw [show ((p + b : ℕ) : ℂ) - v + v - j = ((p + b - j : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Ring.choose_natCast]
  have hc := Ring.choose_smul_choose t (n := p + b - j) (k := p) (by omega)
  rw [nsmul_eq_mul, show p + b - j - p = b - j by omega] at hc
  rw [← Nat.choose_symm (by omega : p ≤ p + b - j),
    show p + b - j - p = b - j by omega] at hc
  linear_combination Ring.choose ((p + b : ℕ) - v) j * hc
private lemma reindex_support (p q : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ b ∈ range (q + 1), ∑ i ∈ range (p + b + 1), f i b) =
      ∑ i ∈ range (p + q + 1), ∑ b ∈ Icc (i - p) q, f i b :=
  sum_comm' fun b i => by simp only [mem_range, mem_Icc]; omega
private lemma basis_product (p b q : ℕ) (x z : ℂ) :
    Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b =
      ∑ i ∈ range (p + b + 1),
        (∑ a ∈ range (b + 1), Ring.choose ((p : ℂ) + b - q - z) a *
          Ring.choose ((q : ℂ) + z) (b - a) * Ring.choose ((a : ℂ) - q) (p + b - i)) *
            Ring.choose (2 * x + z) i := by
  have hs := shifted_product p b (2 * x + z - q) ((q : ℂ) + z)
  rw [show 2 * x + z - q + b - ((q : ℂ) + z) = 2 * x - 2 * q + b by ring] at hs
  rw [← hs]
  have he (a : ℕ) : Ring.choose (2 * x + z - q + a) (p + b) =
      ∑ i ∈ range (p + b + 1), Ring.choose (2 * x + z) i *
        Ring.choose ((a : ℂ) - q) (p + b - i) := by
    rw [show 2 * x + z - q + a = (2 * x + z) + ((a : ℂ) - q) by ring,
      add_choose_eq_sum_range (2 * x + z) ((a : ℂ) - q) (p + b)]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [show ((p + b : ℕ) : ℂ) - ((q : ℂ) + z) = (p : ℂ) + b - q - z by push_cast; ring]
  ring

/-- For natural `q` and complex `x`, `4 ^ q * Ring.choose x q` is the sum over `b ≤ q` of
`2 ^ b * (2 * q - b).choose q * Ring.choose (2 * x - 2 * q + b) b`. Both sides satisfy
`(q + 1) * f (q + 1) x = 4 * x * f q (x - 1)`; for the sum, the difference telescopes (`G` below).
The proof of `bishopsWhite_eq_quasi` uses the same recursion. -/
private lemma doubled_choose_expansion (q : ℕ) (x : ℂ) :
    (∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
      Ring.choose (2 * x - 2 * q + b) b) = (4 : ℂ) ^ q * Ring.choose x q := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    let h (b : ℕ) : ℂ := Ring.choose (2 * x - 2 * (q + 1 : ℕ) + b) b
    let G (b : ℕ) : ℂ := b * 2 ^ b * ((2 * q + 1 - b).choose q : ℂ) * h b
    have hstep (b : ℕ) (hb : b ∈ range (q + 1)) :
        (q + 1 : ℂ) * (2 ^ b * ((2 * (q + 1) - b).choose (q + 1) : ℂ) * h b) =
          4 * x * (2 ^ b * ((2 * q - b).choose q : ℂ) * h b) + (G b - G (b + 1)) := by
      have hb' := mem_range.mp hb
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : b ≤ 2 * q)
      have h₀ := congrArg (Nat.cast (R := ℂ)) hn
      have h₁ := congrArg (Nat.cast (R := ℂ)) (Nat.add_one_mul_choose_eq (n + 1) q)
      have h₂ := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul_succ_eq n q)
      have h₃ := Ring.choose_add_smul_choose (2 * x - 2 * (q + 1 : ℕ) + b) b 1
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at h₃
      push_cast [Nat.cast_sub (by omega : q ≤ n + 1)] at h₀ h₁ h₂ h₃
      simp only [G, h, show 2 * (q + 1) - b = n + 2 by omega, show 2 * q - b = n by omega,
        show 2 * q + 1 - b = n + 1 by omega, show 2 * q + 1 - (b + 1) = n by omega]
      push_cast
      rw [← add_assoc]
      set H := Ring.choose (2 * x - 2 * ((q : ℂ) + 1) + b) b
      linear_combination 2 ^ b * H * ((n + 1).choose q - 2 * n.choose q) * h₀ -
        2 ^ b * H * h₁ - 2 * 2 ^ b * H * h₂ + 2 ^ (b + 1) * n.choose q * h₃
    have hq := ih (x - 1)
    simp_rw [show ∀ b : ℕ, 2 * (x - 1) - 2 * q + b = 2 * x - 2 * (q + 1 : ℕ) + b by
      intro b; push_cast; ring] at hq
    have hc := Ring.choose_smul_choose x (n := q + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
      Nat.add_sub_cancel] at hc
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := ℂ) q)
    rw [sum_range_succ, mul_add, mul_sum, sum_congr rfl hstep, sum_add_distrib, ← mul_sum,
      sum_range_sub', hq]
    simp only [G, h, show 2 * q + 1 - (q + 1) = q by omega,
      show 2 * (q + 1) - (q + 1) = q + 1 by omega, Nat.choose_self]
    push_cast at hc ⊢
    linear_combination -4 ^ (q + 1) * hc

/-- **Santos's expansion of a product of binomial coefficients.** For natural numbers $p$, $q$
and complex numbers $x$, $z$,
$$\binom{2x + z - q}{p} \binom{x}{q} = \sum_{i=0}^{p+q} \beta_i(p, q, z) \binom{2x + z}{i},$$
where $\beta_i(p, q, z)$ are Santos's coefficients and, for complex $w$ and natural $n$,
$\binom{w}{n} = w(w-1)\cdots(w-n+1)/n!$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9 (`jis-2025-25.8.6-lem-9`). -/
public theorem choose_mul_choose_eq_sum_santosBeta (p q : ℕ) (x z : ℂ) :
    Ring.choose (2 * x + z - q) p * Ring.choose x q =
      ∑ i ∈ range (p + q + 1), santosBeta i p q z * Ring.choose (2 * x + z) i
    := by
  have hdup := doubled_choose_expansion q x
  have hpow : (4 : ℂ) ^ q = 2 ^ (2 * q) := by
    norm_num [pow_mul]
  calc
    _ = 1 / (2 : ℂ) ^ (2 * q) *
        (Ring.choose (2 * x + z - q) p *
          ∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
            Ring.choose (2 * x - 2 * q + b) b) := by
      rw [hdup, hpow]
      field_simp
    _ = 1 / (2 : ℂ) ^ (2 * q) *
        (∑ b ∈ range (q + 1), ∑ i ∈ range (p + b + 1),
          2 ^ b * ((2 * q - b).choose q : ℂ) *
            (∑ a ∈ range (b + 1), Ring.choose ((p : ℂ) + b - q - z) a *
              Ring.choose ((q : ℂ) + z) (b - a) * Ring.choose ((a : ℂ) - q) (p + b - i)) *
                Ring.choose (2 * x + z) i) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [show Ring.choose (2 * x + z - q) p *
          (2 ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (2 * x - 2 * q + b) b) =
          (2 ^ b * ((2 * q - b).choose q : ℂ)) *
            (Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b) by ring,
        basis_product, mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [reindex_support, mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [santosBeta, sum_mul, mul_sum]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro a ha
      ring

end MetaMathlibExt
