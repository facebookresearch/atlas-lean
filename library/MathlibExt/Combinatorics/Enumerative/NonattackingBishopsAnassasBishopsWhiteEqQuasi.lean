/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Tactic.LinearCombination

/-!
# Quasi-polynomial formula for bishops on white squares

This module proves `bishopsWhite_eq_quasi` for all natural board sizes and bishop counts.
The proof applies Ward's identity on the support of the white-board sum, expands its binomial
products using `santosBeta`, and converts the binomial basis to powers using first-kind Stirling
numbers. The support argument also covers bishop counts larger than the board size. The
expansion is proved with any $N = (m - z) / 2 \le m$ in place of $\lceil m/2 \rceil$, so that the
black-square formula reuses it.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 10 (`jis-2025-25.8.6-thm-10`).
-/

namespace MetaMathlibExt

open Finset

private theorem colorSum_eq_associated_binomial (N m k : ℕ) (hNm : N ≤ m) :
    (∑ q ∈ range (k + 1),
      (N.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ q ∈ range (k + 1), ∑ p ∈ range (k - q + 1),
        (twoAssocStirlingSecond (k - q + p) p : ℂ) *
          Ring.choose ((m : ℂ) - q) (k - q + p) * Ring.choose (N : ℂ) q := by
  refine sum_congr rfl fun q hq => ?_
  have hqk := mem_range_succ_iff.mp hq
  rw [← sum_mul, Ring.choose_natCast, mul_comm]
  obtain hqN | hqN := lt_or_ge N q
  · simp [Nat.choose_eq_zero_of_lt hqN]
  congr 1
  simp_rw [show (m : ℂ) - q = (m - q : ℕ) by rw [Nat.cast_sub (hqN.trans hNm)],
    Ring.choose_natCast]
  obtain hkm | hkm := le_or_gt k m
  · rw [show (m : ℤ) - q = (m - q : ℕ) by omega,
      show (m : ℤ) - k = (m - q - (k - q) : ℕ) by omega, extStirlingSecond_natCast]
    exact_mod_cast stirlingSecond_sub_eq_sum_associated (m - q) (k - q) (by omega)
  · rw [extStirlingSecond, ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero]
    refine (sum_eq_zero fun p _ => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The binomial coefficient $\binom{x}{n}$ of a complex `x` and a natural `n`, expanded in powers
of `x` by signed Stirling numbers of the first kind. -/
private theorem choose_eq_stirlingFirst_sum (x : ℂ) (n : ℕ) :
    Ring.choose x n = ∑ d ∈ range (n + 1),
      (-1) ^ (n - d) / (n.factorial : ℂ) * (Nat.stirlingFirst n d : ℂ) * x ^ d := by
  have h : (n.factorial : ℂ) * Ring.choose x n =
      ∑ d ∈ range (n + 1), (-1) ^ (n + d) * (Nat.stirlingFirst n d : ℂ) * x ^ d := by
    induction n with
    | zero => simp
    | succ n ih =>
      let F (d : ℕ) : ℂ := (-1) ^ (n + d) * (Nat.stirlingFirst n d : ℂ) * x ^ d
      have hF (d : ℕ) : (-1) ^ (n + 1 + (d + 1)) * (Nat.stirlingFirst (n + 1) (d + 1) : ℂ) *
          x ^ (d + 1) = (x - n) * F d - n * (F (d + 1) - F d) := by
        simp only [F, Nat.stirlingFirst_succ_succ]
        push_cast
        ring
      have h₀ : (n : ℂ) * Nat.stirlingFirst n 0 = 0 := by cases n <;> simp
      have hc := Ring.choose_smul_choose x (n := n + 1) (k := n) n.le_succ
      simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at hc
      rw [sum_range_succ', sum_congr rfl fun d _ => hF d, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_range_sub, ← ih, Nat.stirlingFirst_succ_zero, Nat.factorial_succ]
      simp only [F, Nat.stirlingFirst_eq_zero_of_lt n.lt_succ_self]
      push_cast at hc ⊢
      linear_combination n.factorial * hc - (-1) ^ n * h₀
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← mul_right_inj' hn, h, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [show n + d = n - d + 2 * d by have := mem_range.mp hd; omega, pow_add, pow_mul]
  field_simp
  simp

private theorem quasi_eq_binomial_sum (x z : ℂ) (k : ℕ) :
    (∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d z * x ^ d) =
      ∑ i ∈ range (2 * k + 1), Ring.choose x i *
        ∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z := by
  simp_rw [choose_eq_stirlingFirst_sum, bishopColorQuasiCoeff, sum_mul]
  rw [sum_comm' (t' := range (2 * k + 1)) (s' := fun i => range (i + 1)) fun d i => by
    simp only [mem_range, mem_Icc]; omega]
  exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => mul_right_comm ..

/-- Chu–Vandermonde for complex `x`, `y` and natural `n`, as a sum over `range (n + 1)`. -/
private theorem choose_add_eq_sum (x y : ℂ) (n : ℕ) :
    Ring.choose (x + y) n = ∑ i ∈ range (n + 1), Ring.choose x i * Ring.choose y (n - i) := by
  rw [Ring.add_choose_eq n (Commute.all x y), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- For complex `t` and natural `q`, the binomial coefficient $\binom{t/2}{q}$ as a weighted sum of
$\binom{t+b-2q}{b}$ over `b ≤ q`. After multiplication by `2 ^ (2 * q)`, both sides satisfy
`(q + 1) * f (q + 1) t = 2 * t * f q (t - 2)`; for the sum, the difference telescopes. -/
private theorem choose_half_eq_sum (t : ℂ) (q : ℕ) :
    Ring.choose (t / 2) q = 1 / 2 ^ (2 * q) *
      ∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
        Ring.choose (t + b - 2 * q) b := by
  rw [one_div, eq_inv_mul_iff_mul_eq₀ (by simp), pow_mul]
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    let h (b : ℕ) : ℂ := Ring.choose (t + b - 2 * (q + 1 : ℕ)) b
    let G (b : ℕ) : ℂ := b * 2 ^ b * ((2 * q + 1 - b).choose q : ℂ) * h b
    have hstep (b : ℕ) (hb : b ∈ range (q + 1)) :
        (q + 1 : ℂ) * (2 ^ b * ((2 * (q + 1) - b).choose (q + 1) : ℂ) * h b) =
          2 * t * (2 ^ b * ((2 * q - b).choose q : ℂ) * h b) + (G b - G (b + 1)) := by
      have hb' := mem_range.mp hb
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : b ≤ 2 * q)
      have h₀ := congrArg (Nat.cast (R := ℂ)) hn
      have h₁ := congrArg (Nat.cast (R := ℂ)) (Nat.add_one_mul_choose_eq (n + 1) q)
      have h₂ := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul_succ_eq n q)
      have h₃ := Ring.choose_add_smul_choose (t + b - 2 * (q + 1 : ℕ)) b 1
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at h₃
      push_cast [Nat.cast_sub (by omega : q ≤ n + 1)] at h₀ h₁ h₂ h₃
      simp only [G, h, show 2 * (q + 1) - b = n + 2 by omega, show 2 * q - b = n by omega,
        show 2 * q + 1 - b = n + 1 by omega, show 2 * q + 1 - (b + 1) = n by omega]
      push_cast
      rw [show t + (b + 1) - 2 * ((q : ℂ) + 1) = t + b - 2 * (q + 1) + 1 by ring]
      set H := Ring.choose (t + b - 2 * ((q : ℂ) + 1)) b
      linear_combination 2 ^ b * H * ((n + 1).choose q - 2 * n.choose q) * h₀ -
        2 ^ b * H * h₁ - 2 * 2 ^ b * H * h₂ + 2 ^ (b + 1) * n.choose q * h₃
    have hq := ih (t - 2)
    simp_rw [show ∀ b : ℕ, t - 2 + b - 2 * q = t + b - 2 * (q + 1 : ℕ) by
      intro b; push_cast; ring] at hq
    have hc := Ring.choose_smul_choose (t / 2) (n := q + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
      Nat.add_sub_cancel, show t / 2 - 1 = (t - 2) / 2 by ring] at hc
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := ℂ) q)
    rw [sum_range_succ, mul_add, mul_sum, sum_congr rfl hstep, sum_add_distrib, ← mul_sum,
      sum_range_sub', ← hq]
    simp only [G, h, show 2 * q + 1 - (q + 1) = q by omega,
      show 2 * (q + 1) - (q + 1) = q + 1 by omega, Nat.choose_self]
    push_cast at hc ⊢
    linear_combination (2 ^ 2) ^ (q + 1) * hc

/-- A product of binomial coefficients with complex `x`, `t` and natural `p`, `b`, expanded over
$\binom{x+a}{p+b}$ for `a ≤ b`: Chu–Vandermonde for both `x + a` and `x + b - t`, with trinomial
revision. -/
private theorem choose_product_shift (x t : ℂ) (p b : ℕ) :
    Ring.choose x p * Ring.choose (x + b - t) b =
      ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
        Ring.choose t (b - a) * Ring.choose (x + a) (p + b) := by
  have hx (a : ℕ) (ha : a ∈ range (b + 1)) : Ring.choose (x + a) (p + b) =
      ∑ j ∈ range (a + 1), (a.choose j : ℂ) * Ring.choose x (p + b - j) := by
    simp_rw [add_comm x, choose_add_eq_sum, Ring.choose_natCast]
    refine (sum_subset (range_mono (by have := mem_range.mp ha; omega)) fun j _ hj => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul]
  rw [sum_congr rfl fun a ha => by rw [hx a ha, mul_sum],
    sum_comm' (t' := range (b + 1)) (s' := fun j => Ico j (b + 1)) fun a j => by
      simp only [mem_range, mem_Ico]; omega,
    show x + b - t = ((p + b : ℕ) - t) + (x - p) by push_cast; ring, choose_add_eq_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.mp hj)
  have h₁ := Ring.choose_smul_choose x (n := p + c) (k := p) (by omega)
  have h₂ := choose_add_eq_sum ((p + (j + c) : ℕ) - t - j) t c
  rw [show ((p + (j + c) : ℕ) - t - j + t : ℂ) = (p + c : ℕ) by push_cast; ring,
    Ring.choose_natCast, ← Nat.choose_symm_add] at h₂
  simp only [nsmul_eq_mul, Nat.add_sub_cancel_left] at h₁
  rw [sum_Ico_eq_sum_range, show j + c + 1 - j = c + 1 by omega,
    show p + (j + c) - j = p + c by omega, Nat.add_sub_cancel_left, mul_left_comm, ← h₁, h₂,
    sum_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h₃ := Ring.choose_smul_choose ((p + (j + c) : ℕ) - t : ℂ) (n := j + r) (k := j) (by omega)
  simp only [nsmul_eq_mul, Nat.add_sub_cancel_left] at h₃
  rw [show j + c - (j + r) = c - r by omega]
  linear_combination -Ring.choose t (c - r) * Ring.choose x (p + c) * h₃

private theorem santosBeta_binomial_expansion (x z : ℂ) (p q : ℕ) :
    Ring.choose (x - q) p * Ring.choose ((x - z) / 2) q =
      ∑ i ∈ range (p + q + 1), santosBeta i p q z * Ring.choose x i := by
  simp_rw [choose_half_eq_sum, santosBeta, mul_sum, sum_mul]
  rw [← sum_comm' (s := range (q + 1)) (t := fun b => range (p + b + 1)) fun b i => by
    simp only [mem_range, mem_Icc]; omega]
  refine sum_congr rfl fun b _ => ?_
  have h := choose_product_shift (x - q) ((q : ℂ) + z) p b
  rw [show x - q + b - ((q : ℂ) + z) = x - z + b - 2 * q by ring,
    show ((p + b : ℕ) : ℂ) - ((q : ℂ) + z) = (p : ℂ) + b - q - z by push_cast; ring] at h
  rw [mul_left_comm, mul_left_comm (Ring.choose (x - q) p), h, sum_comm]
  simp_rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show x - q + a = x + (a - q) by ring, choose_add_eq_sum x, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

-- The extended Stirling sums counting bishops on either colour, with `N = (m - z) / 2`.
private theorem colorSum_eq_quasi (N m k : ℕ) (z : ℂ) (hNm : N ≤ m)
    (hparity : (N : ℂ) = ((m : ℂ) - z) / 2) :
    (∑ q ∈ range (k + 1),
      (N.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d z * (m : ℂ) ^ d := by
  rw [quasi_eq_binomial_sum, colorSum_eq_associated_binomial N m k hNm, ← sum_flip,
    sum_comm' (t' := range (k + 1)) (s' := fun p => Icc p k) fun j p => by
      simp only [mem_range, mem_Icc]; omega]
  simp_rw [mul_sum]
  rw [← sum_comm' (s := range (k + 1)) (t := fun p => range (k + p + 1)) (t' := range (2 * k + 1))
    fun p i => by simp only [mem_range, mem_Icc]; omega]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hjk := (mem_Icc.mp hj).2
  rw [Nat.sub_sub_self hjk, hparity, mul_assoc, santosBeta_binomial_expansion, mul_sum,
    show j + p + (k - j) + 1 = k + p + 1 by omega, add_comm j p]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **Quasi-polynomial formula for bishops on white squares.** Write $R_W(m, k)$ for the number of
placements of $k$ nonattacking bishops on the white squares (those $(i, j)$ with $i + j$ even) of
the $m \times m$ board $[1, m]^2$, $\pi(m) \in \lbrace 0, 1 \rbrace$ for the remainder of $m$
modulo $2$, and $c_{k,d}(z) \in \mathbb{C}$ for the constituent coefficient of the bishop colour
quasi-polynomials (defined for natural $k, d$ and complex $z$). For all natural numbers $m$ and
$k$, as complex numbers,

$$
R_W(m, k) = \sum_{d=0}^{2k} c_{k,d}\bigl(-\pi(m)\bigr)\, m^d.
$$

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6,
[Theorem 10, (13), p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL28/Santos/santos3.pdf#page=10). -/
public theorem bishopsWhite_eq_quasi (m k : ℕ) :
    (bishopsWhite m k : ℂ) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d (-((m % 2 : ℕ) : ℂ)) * (m : ℂ) ^ d
    := by
  have h : 2 * ((m + 1) / 2) = m + m % 2 := by omega
  have hc : (2 : ℂ) * (((m + 1) / 2 : ℕ) : ℂ) = m + (m % 2 : ℕ) := by exact_mod_cast h
  rw [bishopsWhite_eq_sum]
  push_cast
  exact colorSum_eq_quasi _ m k _ (by omega) (by linear_combination hc / 2)

end MetaMathlibExt
