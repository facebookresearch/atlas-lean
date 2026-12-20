/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Tactic.Linarith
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

open Finset Polynomial

private theorem colorSum_eq_associated_binomial (N m k : ℕ) (hNm : N ≤ m) :
    (∑ q ∈ range (k + 1),
      (N.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ q ∈ range (k + 1), ∑ p ∈ range (k - q + 1),
        (twoAssocStirlingSecond (k - q + p) p : ℂ) *
          Ring.choose ((m : ℂ) - q) (k - q + p) * Ring.choose (N : ℂ) q := by
  refine sum_congr rfl fun q hq => ?_
  have hqk : q ≤ k := by have h := mem_range.mp hq; omega
  by_cases hqm : q ≤ N
  · have hqm' : q ≤ m := by omega
    rw [Ring.choose_natCast]
    by_cases hkm : k ≤ m
    · have hsubm : (m : ℤ) - q = (m - q : ℕ) := by omega
      have hsubk : (m : ℤ) - k = (m - q - (k - q) : ℕ) := by omega
      rw [hsubm, hsubk, extStirlingSecond_natCast]
      have h : (Nat.stirlingSecond (m - q) (m - q - (k - q)) : ℂ) =
          ∑ p ∈ range (k - q + 1),
            (twoAssocStirlingSecond (k - q + p) p : ℂ) * (m - q).choose (k - q + p) := by
        exact_mod_cast stirlingSecond_sub_eq_sum_associated (m - q) (k - q) (by omega)
      rw [h, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have hmcast : (m : ℂ) - q = ((m - q : ℕ) : ℂ) := by
        rw [Nat.cast_sub hqm']
      rw [hmcast, Ring.choose_natCast]
      ring
    · have hz : extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) = 0 := by
        rw [extStirlingSecond, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hz, Nat.cast_zero, mul_zero]
      symm
      refine sum_eq_zero fun p hp => ?_
      have hmcast : (m : ℂ) - q = ((m - q : ℕ) : ℂ) := by
        rw [Nat.cast_sub hqm']
      rw [hmcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_mul]
  · have hz : N.choose q = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero, zero_mul]
    symm
    refine sum_eq_zero fun p _ => ?_
    rw [Ring.choose_natCast, hz, Nat.cast_zero, mul_zero]

private theorem choose_eq_stirlingFirst_sum (x : ℂ) (n : ℕ) :
    Ring.choose x n = ∑ d ∈ range (n + 1),
      (-1) ^ (n - d) / (n.factorial : ℂ) * (Nat.stirlingFirst n d : ℂ) * x ^ d := by
  let f (n d : ℕ) : ℂ := (-1) ^ d * (Nat.stirlingFirst n d : ℂ) * x ^ d
  have hrec (r : ℕ) :
      (∑ d ∈ range (r + 2), f (r + 1) d) =
        ((r : ℂ) - x) * ∑ d ∈ range (r + 1), f r d := by
    have hzero : (r : ℂ) * f r 0 = 0 := by
      cases r <;> simp [f]
    have hshift : (∑ d ∈ range (r + 1), f r (d + 1)) =
        (∑ d ∈ range (r + 1), f r d) - f r 0 := by
      rw [sum_range_succ, sum_range_succ' (f r) r]
      simp [f, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self r)]
    rw [show r + 2 = (r + 1) + 1 by omega, sum_range_succ']
    simp only [f, Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hterm (d : ℕ) : f (r + 1) (d + 1) = (r : ℂ) * f r (d + 1) - x * f r d := by
      simp only [f, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, pow_succ]
      ring
    change (∑ d ∈ range (r + 1), f (r + 1) (d + 1)) = _
    simp_rw [hterm]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hshift]
    rw [mul_sub, hzero]
    ring
  have hpoch (r : ℕ) :
      (descPochhammer ℤ r).smeval x = (-1 : ℂ) ^ r * ∑ d ∈ range (r + 1), f r d := by
    induction r with
    | zero => simp [f]
    | succ r ih =>
      rw [descPochhammer_succ_right, smeval_mul, ih, hrec]
      simp only [smeval_sub, smeval_X, smeval_natCast, pow_zero, nsmul_eq_mul,
        mul_one, pow_succ]
      ring
  have hsign (d : ℕ) (hd : d ≤ n) : (-1 : ℂ) ^ (n - d) = (-1) ^ n * (-1) ^ d := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n + d)]
    congr 1
    omega
  rw [Ring.choose_eq_smul, hpoch]
  simp only [smul_eq_mul, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [hsign d (by have h := mem_range.mp hd; omega)]
  simp only [f, div_eq_mul_inv]
  ring

private theorem quasi_eq_binomial_sum (x z : ℂ) (k : ℕ) :
    (∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d z * x ^ d) =
      ∑ i ∈ range (2 * k + 1), Ring.choose x i *
        ∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
          (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z := by
  let a (i : ℕ) : ℂ := ∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
    (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z
  have hswap :
      (∑ d ∈ range (2 * k + 1), ∑ i ∈ Icc d (2 * k),
        (-1) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) * a i * x ^ d) =
      ∑ i ∈ range (2 * k + 1), ∑ d ∈ range (i + 1),
        (-1) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) * a i * x ^ d := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun t => ⟨t.2, t.1⟩) (fun t => ⟨t.2, t.1⟩)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨d, i⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · rintro ⟨i, d⟩ h
      simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
      omega
    · intro t _
      rfl
    · intro t _
      rfl
  change (∑ d ∈ range (2 * k + 1),
    (∑ i ∈ Icc d (2 * k),
      (-1) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) * a i) * x ^ d) = _
  simp only [sum_mul]
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  change (∑ d ∈ range (i + 1),
    (-1) ^ (i - d) / (i.factorial : ℂ) * (Nat.stirlingFirst i d : ℂ) * a i * x ^ d) =
    Ring.choose x i * a i
  rw [choose_eq_stirlingFirst_sum, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  ring

private theorem choose_half_eq_sum (t : ℂ) (q : ℕ) :
    Ring.choose (t / 2) q = 1 / 2 ^ (2 * q) *
      ∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
        Ring.choose (t + b - 2 * q) b := by
  let c (q b : ℕ) : ℂ := 2 ^ b * ((2 * q - b).choose q : ℂ)
  let H (q : ℕ) (t : ℂ) : ℂ :=
    ∑ b ∈ range (q + 1), c q b * Ring.choose (t + b - 2 * q) b
  have hrec (q : ℕ) (t : ℂ) : (q + 1 : ℂ) * H (q + 1) t = 2 * t * H q (t - 2) := by
    let h (b : ℕ) : ℂ := Ring.choose (t + b - (2 * q + 2)) b
    have hmul (b : ℕ) : t * h b =
        (b + 1 : ℂ) * h (b + 1) + (2 * q + 1 - b : ℂ) * h b := by
      have hp := Ring.choose_add_smul_choose (t + b - (2 * q + 2)) b 1
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at hp
      push_cast at hp
      have hb : t + (b + 1 : ℕ) - (2 * q + 2 : ℂ) =
          t + b - (2 * q + 2) + 1 := by push_cast; ring
      dsimp [h]
      rw [hb]
      linear_combination -hp
    have hcoef0 : (q + 1 : ℂ) * c (q + 1) 0 = 2 * (2 * q + 1) * c q 0 := by
      have h₁ := Nat.add_one_mul_choose_eq (2 * q + 1) q
      have h₂ := Nat.choose_mul_succ_eq (2 * q) q
      have hs : 2 * q + 1 - q = q + 1 := by omega
      rw [hs] at h₂
      have hc : (q + 1) * (2 * q + 2).choose (q + 1) =
          2 * (2 * q + 1) * (2 * q).choose q := by nlinarith
      dsimp [c]
      norm_num only [Nat.sub_zero, pow_zero, one_mul]
      norm_cast
    have hcoef (b : ℕ) (hb : b ≤ q) :
        (q + 1 : ℂ) * c (q + 1) (b + 1) =
          2 * (b + 1) * c q b + 2 * (2 * q - b) * c q (b + 1) := by
      have h₁ := Nat.add_one_mul_choose_eq (2 * q - b) q
      have ht : 2 * (q + 1) - (b + 1) = (2 * q - b) + 1 := by omega
      have h₂ : (2 * q - b) * (2 * q - (b + 1)).choose q =
          (q - b) * (2 * q - b).choose q := by
        by_cases hq : q = 0
        · subst q
          have : b = 0 := by omega
          subst b
          simp
        · have hp : 0 < 2 * q - b := by omega
          have h := Nat.choose_mul_succ_eq (2 * q - b - 1) q
          have hs : 2 * q - b - 1 + 1 = 2 * q - b := by omega
          rw [hs] at h
          have hs' : 2 * q - b - q = q - b := by omega
          rw [hs'] at h
          rw [show 2 * q - b - 1 = 2 * q - (b + 1) by omega] at h
          simpa only [mul_comm] using h
      have hs : 2 * q - b + 1 = b + 1 + 2 * (q - b) := by omega
      have hc : (q + 1) * (2 * (q + 1) - (b + 1)).choose (q + 1) =
          (b + 1) * (2 * q - b).choose q +
            2 * (2 * q - b) * (2 * q - (b + 1)).choose q := by
        rw [ht]
        nlinarith
      have hc' : (q + 1 : ℂ) * ((2 * (q + 1) - (b + 1)).choose (q + 1) : ℂ) =
          (b + 1) * ((2 * q - b).choose q : ℂ) +
            2 * (2 * q - b : ℕ) * ((2 * q - (b + 1)).choose q : ℂ) := by
        exact_mod_cast hc
      have hcast : (2 * q - b : ℕ) = (2 * q - b : ℂ) := by
        push_cast [Nat.cast_sub (by omega : b ≤ 2 * q)]
        rfl
      dsimp [c]
      rw [hcast] at hc'
      rw [pow_succ]
      linear_combination 2 * 2 ^ b * hc'
    have hend : (2 * q + 1 - (q + 1) : ℂ) * c q (q + 1) * h (q + 1) = 0 := by
      by_cases hq : q = 0
      · subst q
        norm_num
      · have hz : (2 * q - (q + 1)).choose q = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [c, hz]
    have hright : 2 * t * H q (t - 2) =
        2 * (∑ b ∈ range (q + 1), (b + 1 : ℂ) * c q b * h (b + 1)) +
          2 * (∑ b ∈ range (q + 1), (2 * q + 1 - b : ℂ) * c q b * h b) := by
      dsimp [H]
      have hh (b : ℕ) : t - 2 + b - 2 * q = t + b - (2 * q + 2 : ℂ) := by ring
      simp_rw [hh]
      change 2 * t * (∑ b ∈ range (q + 1), c q b * h b) = _
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      linear_combination 2 * c q b * hmul b
    have hext : (∑ b ∈ range (q + 1), (2 * q + 1 - b : ℂ) * c q b * h b) =
        ∑ b ∈ range (q + 2), (2 * q + 1 - b : ℂ) * c q b * h b := by
      rw [show q + 2 = (q + 1) + 1 by omega]
      nth_rw 2 [sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hend, add_zero]
    rw [hright, hext]
    dsimp [H]
    push_cast
    have hh (b : ℕ) : t + b - 2 * (q + 1 : ℂ) = t + b - (2 * q + 2) := by ring
    simp_rw [hh]
    change (q + 1 : ℂ) * (∑ b ∈ range ((q + 1) + 1), c (q + 1) b * h b) = _
    rw [sum_range_succ' (fun b => c (q + 1) b * h b) (q + 1)]
    rw [show q + 2 = (q + 1) + 1 by omega,
      sum_range_succ' (fun b => (2 * q + 1 - b : ℂ) * c q b * h b) (q + 1)]
    simp only [mul_add, mul_sum, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    have hsum : (∑ b ∈ range (q + 1), (q + 1 : ℂ) * (c (q + 1) (b + 1) * h (b + 1))) =
        (∑ b ∈ range (q + 1), 2 * ((b + 1 : ℂ) * c q b * h (b + 1))) +
          ∑ b ∈ range (q + 1), 2 * ((2 * q - b : ℂ) * c q (b + 1) * h (b + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have hb' : b ≤ q := by have h := mem_range.mp hb; omega
      linear_combination hcoef b hb' * h (b + 1)
    rw [hsum]
    have hsub (b : ℕ) : (2 * q + 1 - (b + 1) : ℂ) = 2 * q - b := by ring
    simp_rw [hsub]
    linear_combination hcoef0 * h 0
  have hmain (q : ℕ) (t : ℂ) : H q t = 2 ^ (2 * q) * Ring.choose (t / 2) q := by
    induction q generalizing t with
    | zero => simp [H, c]
    | succ q ih =>
      have h := hrec q t
      rw [ih] at h
      have hp := Ring.choose_smul_choose (t / 2) (n := q + 1) (k := 1) (by omega)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
        Nat.add_sub_cancel] at hp
      push_cast at hp
      have ht : (t - 2) / 2 = t / 2 - 1 := by ring
      rw [ht] at h
      have hpw : 2 ^ (2 * (q + 1)) = (4 : ℂ) * 2 ^ (2 * q) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]
        ring
      apply mul_left_cancel₀ (show (q + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero q)
      rw [h, hpw]
      linear_combination -4 * 2 ^ (2 * q) * hp
  change Ring.choose (t / 2) q = 1 / 2 ^ (2 * q) * H q t
  rw [hmain]
  field_simp

private theorem choose_product_shift (x t : ℂ) (p b : ℕ) :
    Ring.choose x p * Ring.choose (x + b - t) b =
      ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
        Ring.choose t (b - a) * Ring.choose (x + a) (p + b) := by
  have hconv (r : ℕ) (hr : r ≤ b) :
      (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
        Ring.choose t (b - a) * (a.choose r : ℂ)) =
      Ring.choose ((p + b : ℕ) - t) r * ((p + b - r).choose (b - r) : ℂ) := by
    let f (a : ℕ) : ℂ := Ring.choose ((p + b : ℕ) - t) a *
      Ring.choose t (b - a) * (a.choose r : ℂ)
    have hz : (∑ a ∈ range r, f a) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp ha)]
    have hcut : (∑ a ∈ range (b + 1), f a) = ∑ u ∈ range (b - r + 1), f (r + u) := by
      rw [show b + 1 = r + (b - r + 1) by omega, sum_range_add, hz, zero_add]
    change (∑ a ∈ range (b + 1), f a) = _
    rw [hcut]
    have hterm (u : ℕ) : f (r + u) =
        Ring.choose ((p + b : ℕ) - t) r *
          (Ring.choose ((p + b : ℕ) - t - r) u * Ring.choose t (b - r - u)) := by
      have h := Ring.choose_smul_choose ((p + b : ℕ) - t) (n := r + u) (k := r) (by omega)
      simp only [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
      dsimp [f]
      rw [show b - (r + u) = b - r - u by omega]
      linear_combination h * Ring.choose t (b - r - u)
    simp_rw [hterm]
    rw [← mul_sum]
    have hv := Ring.add_choose_eq (r := ((p + b : ℕ) : ℂ) - t - r) (s := t) (b - r)
      (Commute.all _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    have htop : ((p + b : ℕ) : ℂ) - t - r + t = ((p + b - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : r ≤ p + b)]
      ring
    rw [htop, Ring.choose_natCast] at hv
    rw [← hv]
  have hleft : Ring.choose x p * Ring.choose (x + b - t) b =
      ∑ u ∈ range (b + 1),
        ((p + u).choose p : ℂ) * Ring.choose x (p + u) *
          Ring.choose ((p + b : ℕ) - t) (b - u) := by
    have hv := Ring.add_choose_eq (r := x - p) (s := ((p + b : ℕ) : ℂ) - t) b
      (Commute.all _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    have htop : x - p + (((p + b : ℕ) : ℂ) - t) = x + b - t := by push_cast; ring
    rw [htop] at hv
    rw [hv, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have h := Ring.choose_smul_choose x (n := p + u) (k := p) (by omega)
    simp only [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
    linear_combination -h * Ring.choose ((p + b : ℕ) - t) (b - u)
  have hexpand : (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
        Ring.choose t (b - a) * Ring.choose (x + a) (p + b)) =
      ∑ l ∈ range (p + b + 1), Ring.choose x l *
        ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
          Ring.choose t (b - a) * (a.choose (p + b - l) : ℂ) := by
    have hv (a : ℕ) := Ring.add_choose_eq (r := x) (s := (a : ℂ)) (p + b) (Commute.all _ _)
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Ring.choose_natCast] at hv
    simp_rw [hv, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hleft, hexpand]
  have hcut : (∑ l ∈ range (p + b + 1), Ring.choose x l *
        ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
          Ring.choose t (b - a) * (a.choose (p + b - l) : ℂ)) =
      ∑ u ∈ range (b + 1), Ring.choose x (p + u) *
        ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
          Ring.choose t (b - a) * (a.choose (b - u) : ℂ) := by
    rw [show p + b + 1 = p + (b + 1) by omega, sum_range_add]
    have hz : (∑ l ∈ range p, Ring.choose x l *
        ∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
          Ring.choose t (b - a) * (a.choose (p + b - l) : ℂ)) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have hl' := mem_range.mp hl
      have hs : (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - t) a *
          Ring.choose t (b - a) * (a.choose (p + b - l) : ℂ)) = 0 := by
        refine sum_eq_zero fun a ha => ?_
        have ha' := mem_range.mp ha
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [hs, mul_zero]
    rw [hz, zero_add]
    simp only [Nat.add_sub_add_left]
  rw [hcut]
  refine sum_congr rfl fun u hu => ?_
  have hu' : u ≤ b := by have h := mem_range.mp hu; omega
  rw [hconv (b - u) (by omega)]
  have hidx : p + b - (b - u) = p + u := by omega
  rw [hidx, show b - (b - u) = u by omega]
  have hc := Nat.choose_symm (by omega : u ≤ p + u)
  simp only [Nat.add_sub_cancel] at hc
  rw [hc]
  ring

private theorem santosBeta_binomial_expansion (x z : ℂ) (p q : ℕ) :
    Ring.choose (x - q) p * Ring.choose ((x - z) / 2) q =
      ∑ i ∈ range (p + q + 1), santosBeta i p q z * Ring.choose x i := by
  have hproduct (b : ℕ) :
      Ring.choose (x - q) p * Ring.choose (x - z + b - 2 * q) b =
        ∑ a ∈ range (b + 1), Ring.choose ((p : ℂ) + b - q - z) a *
          Ring.choose ((q : ℂ) + z) (b - a) * Ring.choose (x + a - q) (p + b) := by
    have h := choose_product_shift (x - q) ((q : ℂ) + z) p b
    have h₁ : x + b - q - ((q : ℂ) + z) = x - z + b - 2 * q := by ring
    have h₂ : ((p + b : ℕ) : ℂ) - ((q : ℂ) + z) = (p : ℂ) + b - q - z := by
      push_cast
      ring
    have h₃ (a : ℕ) : x - q + a = x + a - q := by ring
    simpa only [h₁, h₂, h₃] using h
  have hv (a b : ℕ) : Ring.choose (x + a - q) (p + b) =
      ∑ i ∈ range (p + b + 1), Ring.choose x i * Ring.choose ((a : ℂ) - q) (p + b - i) := by
    have h := Ring.add_choose_eq (r := x) (s := (a : ℂ) - q) (p + b) (Commute.all _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [add_sub_assoc] using h
  rw [choose_half_eq_sum]
  have heval : Ring.choose (x - q) p *
      (1 / 2 ^ (2 * q) * ∑ b ∈ range (q + 1),
        2 ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (x - z + b - 2 * q) b) =
      ∑ b ∈ range (q + 1), ∑ a ∈ range (b + 1), ∑ i ∈ range (p + b + 1),
        1 / 2 ^ (2 * q) * (2 ^ b * ((2 * q - b).choose q : ℂ)) *
          (Ring.choose ((p : ℂ) + b - q - z) a * Ring.choose ((q : ℂ) + z) (b - a)) *
            Ring.choose ((a : ℂ) - q) (p + b - i) * Ring.choose x i := by
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    calc
      _ = 1 / 2 ^ (2 * q) * (2 ^ b * ((2 * q - b).choose q : ℂ)) *
          (Ring.choose (x - q) p * Ring.choose (x - z + b - 2 * q) b) := by ring
      _ = _ := by
        rw [hproduct]
        simp_rw [hv, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        refine sum_congr rfl fun i _ => ?_
        ring
  rw [heval]
  simp only [santosBeta, mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun t => ⟨⟨t.2, t.1.1⟩, t.1.2⟩)
    (fun t => ⟨⟨t.1.2, t.2⟩, t.1.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨b, a⟩, i⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · rintro ⟨⟨i, b⟩, a⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · intro t _
    rfl
  · intro t _
    rfl
  · rintro ⟨⟨b, a⟩, i⟩ _
    simp only
    ring

-- The extended Stirling sums counting bishops on either colour, with `N = (m - z) / 2`.
private theorem colorSum_eq_quasi (N m k : ℕ) (z : ℂ) (hNm : N ≤ m)
    (hparity : (N : ℂ) = ((m : ℂ) - z) / 2) :
    (∑ q ∈ range (k + 1),
      (N.choose q : ℂ) * (extStirlingSecond ((m : ℤ) - q) ((m : ℤ) - k) : ℂ)) =
      ∑ d ∈ range (2 * k + 1), bishopColorQuasiCoeff k d z * (m : ℂ) ^ d := by
  rw [quasi_eq_binomial_sum, colorSum_eq_associated_binomial N m k hNm]
  have hexpand :
      (∑ q ∈ range (k + 1), ∑ p ∈ range (k - q + 1),
        (twoAssocStirlingSecond (k - q + p) p : ℂ) *
          Ring.choose ((m : ℂ) - q) (k - q + p) *
            Ring.choose (N : ℂ) q) =
      ∑ q ∈ range (k + 1), ∑ p ∈ range (k - q + 1), ∑ i ∈ range (k + p + 1),
        (twoAssocStirlingSecond (k - q + p) p : ℂ) *
          santosBeta i (k - q + p) q z * Ring.choose (m : ℂ) i := by
    refine sum_congr rfl fun q hq => ?_
    have hq' : q ≤ k := by have h := mem_range.mp hq; omega
    refine sum_congr rfl fun p _ => ?_
    rw [hparity, mul_assoc, santosBeta_binomial_expansion, mul_sum]
    rw [show k - q + p + q + 1 = k + p + 1 by omega]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand]
  change (∑ q ∈ range (k + 1), ∑ p ∈ range (k - q + 1), ∑ i ∈ range (k + p + 1),
    (twoAssocStirlingSecond (k - q + p) p : ℂ) *
      santosBeta i (k - q + p) q z * Ring.choose (m : ℂ) i) =
    ∑ i ∈ range (2 * k + 1), Ring.choose (m : ℂ) i *
      ∑ p ∈ Icc (i - k) k, ∑ j ∈ Icc p k,
        (twoAssocStirlingSecond (p + j) p : ℂ) * santosBeta i (p + j) (k - j) z
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun t => ⟨⟨t.2, t.1.2⟩, k - t.1.1⟩)
    (fun t => ⟨⟨k - t.2, t.1.2⟩, t.1.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨q, p⟩, i⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · rintro ⟨⟨i, p⟩, j⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · rintro ⟨⟨q, p⟩, i⟩ h
    simp only [mem_sigma, mem_range] at h
    have hq : k - (k - q) = q := by omega
    simp [hq]
  · rintro ⟨⟨i, p⟩, j⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h
    have hj : k - (k - j) = j := by omega
    simp [hj]
  · rintro ⟨⟨q, p⟩, i⟩ h
    simp only [mem_sigma, mem_range] at h
    have hq : k - (k - q) = q := by omega
    have hj : k - q + p = p + (k - q) := by omega
    simp only [hq, hj]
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
