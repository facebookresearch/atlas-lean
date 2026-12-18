/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Waring's weighted central binomial sum

Weighted Pascal antidiagonals give the two-variable power-sum formula when the variables
sum to one. Applying it to the squared half-angle cosine and sine and integrating against
a symmetric weight gives the gamma-binomial identity.
-/

open Complex Finset MeasureTheory
open Set (EqOn Ioo)

namespace MetaMathlibExt

-- The weighted Pascal antidiagonal satisfies the two-term recurrence for tilings.
private def tile (n : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ antidiagonal n, (p.1.choose p.2 : ℂ) * z ^ p.2

private lemma tile_rec (n : ℕ) (z : ℂ) : tile (n + 2) z = tile (n + 1) z + z * tile n z := by
  unfold tile
  rw [Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_succ' n]
  simp [Nat.choose_succ_succ, mul_add, sum_add_distrib, mul_sum, pow_succ,
    mul_comm, mul_assoc, add_comm, add_left_comm]

private lemma tile_truncate (n m : ℕ) (hm : n / 2 ≤ m) (hm' : m ≤ n) (z : ℂ) :
    tile n z = ∑ k ∈ range (m + 1), ((n - k).choose k : ℂ) * z ^ k := by
  unfold tile
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hm'))
  intro k hk hkm
  have hle := mem_range.mp hk
  have hlt : m < k := by simpa using hkm
  simp [Nat.choose_eq_zero_of_lt (show n - k < k by omega)]

-- The power sum and 2 * tile(n) - tile(n-1) have the same recurrence and initial values.
private lemma powers_eq_tile (x y : ℂ) (hxy : x + y = 1) (n : ℕ) :
    x ^ (n + 1) + y ^ (n + 1) = 2 * tile (n + 1) (-(x*y)) - tile n (-(x*y)) := by
  have hrec (j : ℕ) : x ^ (j + 2) + y ^ (j + 2) =
      (x ^ (j + 1) + y ^ (j + 1)) + (-(x*y)) * (x ^ j + y ^ j) := by
    rw [show x ^ (j + 2) = x ^ j * x ^ 2 by rw [pow_add],
      show y ^ (j + 2) = y ^ j * y ^ 2 by rw [pow_add], pow_succ x j, pow_succ y j]
    linear_combination (x ^ j * x + y ^ j * y) * hxy
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tile, Finset.Nat.antidiagonal_succ, hxy]
  | one =>
    rw [show (1 : ℕ) + 1 = 0 + 2 by decide, hrec, tile_rec]
    simp [tile, Finset.Nat.antidiagonal_succ, hxy]; ring
  | more n ih₀ ih₁ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, hrec, ih₁, ih₀]
    linear_combination -2 * tile_rec (n + 1) (-(x*y)) + tile_rec n (-(x*y))

private lemma waring_unit_sum (x y : ℂ) (hxy : x + y = 1) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ range (n / 2 + 1), ((n : ℂ) / ((n : ℂ) - k) * ((n - k).choose k : ℂ)) *
      (-(x*y)) ^ k = x ^ n + y ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [powers_eq_tile x y hxy j, tile_truncate (j + 1) ((j+1)/2) le_rfl (by omega),
    tile_truncate j ((j+1)/2) (by omega) (by omega), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hkj : k ≤ j := by omega
  have hc := congrArg (fun m : ℕ => (m : ℂ)) (Nat.choose_mul_succ_eq (j-k) k)
  have hstep : j - k + 1 = j + 1 - k := by omega
  have hle : k ≤ j - k + 1 := by omega
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle, Nat.cast_sub hkj] at hc
  rw [hstep] at hc
  have hd : (j : ℂ) + 1 - k ≠ 0 := by
    have h : (k : ℝ) < (j : ℝ) + 1 := by exact_mod_cast (show k < j + 1 by omega)
    exact sub_ne_zero.mpr (by intro e; have := congrArg Complex.re e; simp at this; linarith)
  rw [Nat.cast_succ]
  field_simp [hd]
  linear_combination (-(x*y)) ^ k * hc

/-- **Waring-type sum of generalized central binomial coefficients.** Write
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ for the generalized binomial
coefficient. For every integer $n \ge 1$ and every real number $v > -1$,
$$
\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \frac{n}{n-k} \binom{n-k}{k} 2^{-4k}
\binom{2k+v}{(2k+v)/2} =
\binom{2n+v}{(2n+v)/2} \binom{v}{v/2} \, 2^{1-2n} \binom{n+v}{v/2}^{-1}.
$$

The paper states this for every non-negative integer $n$, but at $n = 0$ the factor
$n/(n-k)$ is $0/0$, and the paper derives the identity from Waring's formula, which it
states for positive $n$ only.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 20 (`integers-2026-A19-thm-20`). -/
public theorem waring_sum_gammaBinom (n : ℕ) (hn : 0 < n) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n / 2 + 1),
        (-1) ^ k * (n : ℂ) / ((n : ℂ) - k) * ((n - k).choose k : ℂ) / 2 ^ (4 * k) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) =
      gammaBinom (2 * n + v) ((2 * n + v) / 2) * gammaBinom v (v / 2) * 2 / 2 ^ (2 * n) *
        (gammaBinom (n + v) (v / 2))⁻¹ := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let a (k : ℕ) : ℂ := 2 * k + v
  let b (k : ℕ) : ℂ := (n : ℂ) / ((n : ℂ) - k) * ((n - k).choose k : ℂ)
  let d : ℂ := (2 : ℂ) ^ (v : ℂ)
  let c : ℂ := (2 : ℂ) ^ (-(v : ℂ)) * Real.pi
  let L (k : ℕ) (x : ℝ) := ((-1 : ℂ) ^ k * b k / 2 ^ (2 * k)) * (Real.sin x : ℂ) ^ a k
  let U (x : ℝ) := C x ^ a n * S x ^ (v : ℂ)
  let V (x : ℝ) := C x ^ (v : ℂ) * S x ^ a n
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl ht))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hv' : -1 < (v : ℂ).re := by simpa using hv
  have ha (k : ℕ) : -1 < (a k).re := by
    norm_num [a, add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmoment (z : ℂ) (hz : -1 < z.re) :
      (∫ x in (0 : ℝ)..Real.pi, (Real.sin x : ℂ) ^ z) =
        (2 : ℂ) ^ (-z) * Real.pi * gammaBinom z (z / 2) := by
    have hΓ : Gamma (z / 2 + 1) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by rw [add_re, div_ofNat_re, one_re]; linarith)
    have hzero : gammaBinom 0 0 = 1 := by simp [gammaBinom, Gamma_one]
    have hcast : gammaBinom (z / 2) 0 = 1 := by simp [gammaBinom, Gamma_one, hΓ]
    simpa [hzero, hcast] using integral_cos_pow_mul_sin_cpow 0 z hz
  have hL (k) : IntervalIntegrable (L k) volume 0 Real.pi := by
    apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [hmoment _ (ha k)]
    have hΓ (z : ℂ) (hz : -1 < z.re) : Gamma (z + 1) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
    have hb := hΓ (a k / 2) (by rw [div_ofNat_re]; linarith [ha k])
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl ht))
      (ofReal_ne_zero.mpr Real.pi_ne_zero))
      (div_ne_zero (hΓ _ (ha k)) (mul_ne_zero hb (by rwa [show a k - a k / 2 = a k / 2 by ring])))
  have hU : IntervalIntegrable U volume 0 Real.pi :=
    intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (ha n) hv'
  have hV : IntervalIntegrable V volume 0 Real.pi :=
    intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ hv' (ha n)
  have hpt : EqOn (fun x => ∑ k ∈ range (n / 2 + 1), L k x)
      (fun x => d * (U x + V x)) (Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hS := Real.sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by linarith)
      (show x / 2 < Real.pi by linarith [Real.pi_pos])
    have hC := Real.cos_pos_of_mem_Ioo (show x / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      constructor <;> linarith [Real.pi_pos])
    have hfull := Real.sin_pos_of_pos_of_lt_pi hx₀ hxπ
    have hs : (Real.sin x : ℂ) = 2 * S x * C x := by
      have h := Real.sin_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      dsimp only [S, C]
      exact_mod_cast h
    have weight : (Real.sin x : ℂ) ^ (v : ℂ) = d * S x ^ (v : ℂ) * C x ^ (v : ℂ) := by
      have h := Real.sin_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      rw [h, ofReal_mul,
        mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS.le) hC.le,
        ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS.le]
      simp only [ofReal_ofNat, d, S, C]
    have splitPow (z : ℂ) (hz : z ≠ 0) (k : ℕ) : z ^ a k = z ^ (2 * k) * z ^ (v : ℂ) := by
      dsimp only [a]
      rw [cpow_add _ _ hz, show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
        cpow_natCast]
    have hsquares : C x ^ 2 + S x ^ 2 = 1 := by
      dsimp only [C,S]; exact_mod_cast Real.cos_sq_add_sin_sq (x / 2)
    calc
      _ = (∑ k ∈ range (n/2 + 1), b k * (-(C x ^ 2 * S x ^ 2)) ^ k) *
          (Real.sin x : ℂ) ^ (v : ℂ) := by
        rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
        dsimp only [L]; rw [splitPow _ (ofReal_ne_zero.mpr hfull.ne')]
        have hratio : (Real.sin x : ℂ) ^ (2*k) / (2 : ℂ) ^ (2*k) = (C x ^ 2 * S x ^ 2) ^ k := by
          rw [← div_pow, pow_mul, hs]; congr 1; ring
        rw [← neg_one_mul (C x ^ 2 * S x ^ 2), mul_pow, ← hratio]; ring
      _ = _ := by
        rw [show (∑ k ∈ range (n/2+1), b k * (-(C x ^ 2 * S x ^ 2)) ^ k) =
          (C x ^ 2)^n + (S x ^ 2)^n from waring_unit_sum _ _ hsquares n hn, weight]
        dsimp only [U,V]
        rw [splitPow _ (ofReal_ne_zero.mpr hC.ne'),
          splitPow _ (ofReal_ne_zero.mpr hS.ne'), pow_mul, pow_mul]
        ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpt
  rw [intervalIntegral.integral_finsetSum (fun k _ => hL k), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hU hV] at hI
  have scale (k : ℕ) : (2 : ℂ) ^ (-a k) = (2 : ℂ) ^ (-(v : ℂ)) / 2 ^ (2*k) := by
    rw [show -a k = -(v : ℂ) - ((2*k : ℕ) : ℂ) by dsimp [a]; push_cast; ring,
      cpow_sub _ _ ht, cpow_natCast]
  have evalL (k : ℕ) : (∫ x in (0 : ℝ)..Real.pi, L k x) =
      c * ((-1)^k * b k / 2^(4*k) * gammaBinom (a k) (a k / 2)) := by
    dsimp only [L]; rw [intervalIntegral.integral_const_mul, hmoment _ (ha k), scale,
      show 4*k = 2*k + 2*k by omega, pow_add]; dsimp only [c]; ring
  have hcpl : gammaBinom (n+v) (a n / 2) = gammaBinom (n+v) ((v : ℂ) / 2) := by
    simp only [gammaBinom, show (n:ℂ) + v - a n / 2 = (v:ℂ) / 2 by dsimp [a]; ring,
      show (n:ℂ) + v - (v:ℂ) / 2 = a n / 2 by dsimp [a]; ring, mul_comm (Gamma (a n / 2 + 1))]
  have hav : (a n + v) / 2 = n + v := by dsimp [a]; ring
  have hd : d * (2 : ℂ) ^ (-a n - v) * Real.pi = c / 2^(2*n) := by
    dsimp only [d,c]; rw [← cpow_add _ _ ht, show (v:ℂ) + (-a n - v) = -a n by ring, scale]; ring
  dsimp only [U, V, C, S] at hI
  rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ (ha n) hv',
    integral_cos_half_cpow_mul_sin_half_cpow _ _ hv' (ha n), hav,
    add_comm (v:ℂ) (a n), hav, hcpl, show -(v:ℂ) - a n = -a n - v by ring] at hI
  simp only [evalL, ← mul_sum] at hI
  apply mul_left_cancel₀ hc
  refine Eq.trans (congrArg (c * ·) (sum_congr rfl fun k _ => ?_)) (hI.trans ?_)
  · dsimp only [a, b]; ring
  dsimp only [a] at hd ⊢
  linear_combination (gammaBinom (2*n+v) ((2*n+v)/2) * gammaBinom v (v/2) *
    (gammaBinom (n+v) ((v:ℂ)/2))⁻¹ * 2) * hd

end MetaMathlibExt
