/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceSpacing
import Mathlib.Tactic

/-!
# Bilinear cancellation on the long interval

For large scales and `s ≥ 1 + step X`, take a unit complex phase on the minor arcs and
two controlled sequences. Apply Cauchy–Schwarz with the reciprocal power as a weight and
expand the remaining square. The symmetric matrix of absolute values of geometric sums
is controlled by its weighted row sums. This bounds the bilinear form when its first
index ranges over the long interval and its second index stays above the splitting
parameter.
-/

open Finset Filter
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

/-- A finite bilinear sum with phase `z^(m n)`, real coefficients and reciprocal powers. -/
@[expose] public def bilinear (s : ℝ) (z : ℂ) (a b : ℕ → ℝ) (I J : Finset ℕ) : ℂ :=
  ∑ m ∈ I, (rho s m : ℂ) * a m * ∑ n ∈ J, (rho s n : ℂ) * b n * (z ^ n) ^ m

variable {s X : ℝ} {z : ℂ} {a b : ℕ → ℝ} {I J : Finset ℕ}

/-- Exchanging both finite sets and their coefficient sequences preserves the bilinear sum. -/
public lemma bilinear_swap (s : ℝ) (z : ℂ) (a b : ℕ → ℝ) (I J : Finset ℕ) :
    bilinear s z a b I J = bilinear s z b a J I := by
  simp only [bilinear, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    ring

private lemma outer_cauchy (s : ℝ) (I : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℂ) :
    ‖∑ m ∈ I, (rho s m : ℂ) * a m * f m‖ ^ 2 ≤
      (∑ m ∈ I, rho s m * a m ^ 2) * ∑ m ∈ I, rho s m * ‖f m‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun m _ => mul_nonneg (rho_nonneg ..) (sq_nonneg _)
  · exact fun m _ => mul_nonneg (rho_nonneg ..) (sq_nonneg _)
  intro m _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  exact le_of_eq (by ring)

private lemma expanded_square (s : ℝ) (z : ℂ) (I J : Finset ℕ) (b : ℕ → ℝ) :
    ∑ m ∈ I, rho s m * ‖∑ n ∈ J, (rho s n : ℂ) * b n * (z ^ n) ^ m‖ ^ 2 ≤
      ∑ n ∈ J, ∑ d ∈ J, rho s n * rho s d * (b n ^ 2 + b d ^ 2) *
        pairSum s I (z ^ n) (z ^ d) := by
  let f (m n : ℕ) := (rho s n : ℂ) * b n * (z ^ n) ^ m
  have h0 : 0 ≤ ∑ m ∈ I, rho s m * ‖∑ n ∈ J, f m n‖ ^ 2 :=
    sum_nonneg fun m _ => mul_nonneg (rho_nonneg ..) (sq_nonneg _)
  rw [← abs_of_nonneg h0, ← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply norm_sum_le_of_le
  intro n _
  rw [sum_comm]
  apply norm_sum_le_of_le
  intro d _
  have he : (∑ m ∈ I, (rho s m : ℂ) * (f m n * conj (f m d))) =
      ((rho s n : ℂ) * rho s d * (b n * (b d : ℂ))) *
        ∑ m ∈ I, (rho s m : ℂ) * (z ^ n * conj (z ^ d)) ^ m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by
      simp only [f, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
      ring
  rw [he, norm_mul, norm_mul, norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg ..)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (rho_nonneg ..) (rho_nonneg ..))
  nlinarith [sq_nonneg (|b n| - |b d|), sq_abs (b n), sq_abs (b d)]


private lemma symmetric_bound {B : ℝ} (b : ℕ → ℝ)
    (hr : ∀ d ∈ J, ∑ n ∈ J, rho s n * pairSum s I (z ^ n) (z ^ d) ≤ B) :
    ∑ n ∈ J, ∑ d ∈ J, rho s n * rho s d * (b n ^ 2 + b d ^ 2) *
      pairSum s I (z ^ n) (z ^ d) ≤ 2 * (∑ n ∈ J, rho s n * b n ^ 2) * B := by
  let t (n d : ℕ) := rho s d * b d ^ 2 * (rho s n * pairSum s I (z ^ n) (z ^ d))
  have ht : ∑ n ∈ J, ∑ d ∈ J, t n d ≤ (∑ n ∈ J, rho s n * b n ^ 2) * B := by
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro d hd
    simp only [t, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr d hd) (mul_nonneg (rho_nonneg ..) (sq_nonneg _))
  calc
    _ = ∑ n ∈ J, ∑ d ∈ J, (t d n + t n d) := by
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro d _
      unfold t
      rw [pairSum_comm s I (z ^ d) (z ^ n)]
      ring
    _ = 2 * ∑ n ∈ J, ∑ d ∈ J, t n d := by
      simp only [sum_add_distrib]
      rw [sum_comm, two_mul]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by norm_num)

/-- At large scales and `s ≥ 1 + step X`, if `z` is a unit complex number satisfying
the minor arc condition and both sequences are controlled, the bilinear sum has norm
at most one on a long interval times any finite set above the splitting parameter. -/
public theorem long_bilinear :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z →
      ∀ {s : ℝ}, 1 + step X ≤ s → ∀ {a b}, Controlled a → Controlled b →
      ∀ N : ℕ, ∀ J : Finset ℕ, (∀ n ∈ J, splitAtScale X < n) →
        ‖bilinear s z a b (Ico (cutoff X) N) J‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), row_bound, energy_bound] with X hx hr he
  intro z hz h s hs a b ha hb N J hl
  let I := Ico (cutoff X) N
  have hx0 : 0 < X := by linarith
  have hr' (d : ℕ) (_hd : d ∈ J) := hr hz h hs N J hl (z ^ d) (by rw [norm_pow, hz, one_pow])
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  refine (outer_cauchy s I a _).trans ?_
  calc
    _ ≤ X ^ 80 * (2 * (∑ n ∈ J, rho s n * b n ^ 2) * (X ^ 180)⁻¹) := by
      exact mul_le_mul (he hs ha I) ((expanded_square s z I J b).trans (symmetric_bound b hr'))
        (sum_nonneg fun _ _ => mul_nonneg (rho_nonneg ..) (sq_nonneg _)) (by positivity)
    _ ≤ X ^ 80 * (2 * X ^ 80 * (X ^ 180)⁻¹) := by
      gcongr
      exact he hs hb J
    _ ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul,
        show X ^ 80 * (2 * X ^ 80) = X ^ 160 * 2 by ring]
      apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity))
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by decide)


/-- For initial intervals `[0,M)` and `[0,N)` with `M,N ≤ cutoff X`, a unit complex phase
and controlled coefficients give an absolute bound of `X^8` if `X ≥ 100` and `s ≥ 1`. -/
public lemma short_bilinear (hx : 100 ≤ X) (hz : ‖z‖ = 1) (hs : 1 ≤ s)
    (ha : Controlled a) (hb : Controlled b) {M N : ℕ}
    (hM : M ≤ cutoff X) (hN : N ≤ cutoff X) :
    ‖bilinear s z a b (range M) (range N)‖ ≤ X ^ 8 := by
  have hn (a : ℕ → ℝ) (m : ℕ) : ‖(rho s m : ℂ) * a m‖ = rho s m * |a m| := by
    simp [abs_of_nonneg (rho_nonneg ..)]
  calc
    _ ≤ ∑ m ∈ range M, rho s m * |a m| * X ^ 4 := by
      apply norm_sum_le_of_le
      intro m _
      rw [norm_mul, hn]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (rho_nonneg ..) (abs_nonneg _))
      refine (norm_sum_le ..).trans ?_
      simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rho_nonneg ..)]
      exact short_bound hx hs hb hN
    _ ≤ X ^ 4 * X ^ 4 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (short_bound hx hs ha hM) (by positivity)
    _ = X ^ 8 := by ring

/-- Split the first range at any threshold `T`, allowing the long interval to be empty. -/
public lemma bilinear_split (s : ℝ) (z : ℂ) (a b : ℕ → ℝ) (J : Finset ℕ) (M T : ℕ) :
    bilinear s z a b (range M) J = bilinear s z a b (range (min M T)) J +
      bilinear s z a b (Ico T M) J := by
  rcases le_total M T with h | h
  · simp [bilinear, min_eq_left h, Ico_eq_empty_of_le h]
  rw [min_eq_right h]
  exact (sum_range_add_sum_Ico _ h).symm

private lemma omit_initial {U : ℕ} (hb : ∀ n ≤ U, b n = 0) (s : ℝ)
    (z : ℂ) (a : ℕ → ℝ) (I : Finset ℕ) (N : ℕ) :
    bilinear s z a b I (range N) = bilinear s z a b I (Ico (U + 1) N) := by
  unfold bilinear
  refine sum_congr rfl fun m _ => congrArg ((rho s m : ℂ) * a m * ·) ?_
  symm
  apply sum_subset
  · exact fun n hn => mem_range.mpr (mem_Ico.mp hn).2
  intro n hn hn'
  have h : n ≤ U := by simp at hn hn'; omega
  rw [hb n h, Complex.ofReal_zero, mul_zero, zero_mul]

/-- For sufficiently large scales and `s ≥ 1 + step X`, a unit complex number on the
minor arcs and controlled sequences vanishing through the splitting parameter give
a bound of `X^8 + 2` on every pair of initial intervals. -/
public theorem typeII_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z →
      ∀ {s : ℝ}, 1 + step X ≤ s → ∀ {a b}, Controlled a → Controlled b →
      (∀ n ≤ splitAtScale X, a n = 0) → (∀ n ≤ splitAtScale X, b n = 0) →
      ∀ M N : ℕ, ‖bilinear s z a b (range M) (range N)‖ ≤ X ^ 8 + 2 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), long_bilinear] with X hx hl
  intro z hz h s hs a b ha hb ha' hb' M N
  have hs' := (le_add_of_nonneg_right (step_pos (by linarith : 0 < X)).le).trans hs
  rw [bilinear_split _ _ _ _ _ M (cutoff X), bilinear_swap s z a b (range _),
    bilinear_split _ _ _ _ _ N (cutoff X), show X ^ 8 + 2 = X ^ 8 + 1 + 1 by ring]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    (short_bilinear hx hz hs' hb ha (min_le_right ..) (min_le_right ..)) ?_)) ?_)
  · rw [omit_initial ha']
    exact hl hz h hs hb ha _ _ fun _ hn => (mem_Ico.mp hn).1
  rw [omit_initial hb']
  exact hl hz h hs ha hb _ _ fun _ hn => (mem_Ico.mp hn).1

end
end MathlibExt.Combinatorics.PrimeWalk
