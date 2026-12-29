/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.NumberTheory.DiophantineApproximation.DistRoundPowFourierExpansion
public import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalEquidistribution

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Average distance from square pyramidal numbers to the nearest square

This module proves `MetaMathlibExt.squarePyramidalSquareDistance_average_asymptotic`: the
average `A(x)` of the distances from the square pyramidal numbers `P_n`, `n ≤ x`, to the nearest
square is `x^{3/2} / (5√3) + O(x^{5/4})`.

The distance is `2 √P_n ‖√P_n‖` up to an error of at most one. The Fourier expansion of `‖u‖`
reduces the weighted sum of `‖√P_n‖ - 1/4` to the exponential sums `∑ e(m √P_n)`. Partial
summation removes the weight. The exponential sums are bounded by `O(√m K^{3/4})` through a
discrete Kusmin–Landau inequality and a discrete second-derivative test, using an explicit lower
bound for the second differences of `√P_n`. The main term comes from comparing `√P_n` with
`n^{3/2} / √3` and summing `n^{3/2}` by telescoping.
-/

open Filter

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma min_error_le_one {a b c d : ℝ}
    (ha : |a - c| ≤ 1) (hb : |b - d| ≤ 1) :
    |min a b - min c d| ≤ 1 := by
  rw [abs_le] at ha hb ⊢
  rcases le_total a b with hab | hba <;>
    rcases le_total c d with hcd | hdc
  · rw [min_eq_left hab, min_eq_left hcd]
    exact ha
  · rw [min_eq_left hab, min_eq_right hdc]
    constructor <;> linarith
  · rw [min_eq_right hba, min_eq_left hcd]
    constructor <;> linarith
  · rw [min_eq_right hba, min_eq_right hdc]
    exact hb

private lemma square_distance_linear_error (p : ℕ) :
    |((min (p - Nat.sqrt p ^ 2) ((Nat.sqrt p + 1) ^ 2 - p) : ℕ) : ℝ) -
      2 * Real.sqrt p * (|Real.sqrt p - round (Real.sqrt p)|)| ≤ 1 := by
  let u : ℝ := Real.sqrt p
  let s : ℝ := Nat.sqrt p
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hsu : s ≤ u := Real.nat_sqrt_le_real_sqrt
  have hus : u ≤ s + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hu2 : u ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hlow : Nat.sqrt p ^ 2 ≤ p := by
    have : s ^ 2 ≤ (p : ℝ) := by nlinarith
    dsimp [s] at this
    exact_mod_cast this
  have hupp : p ≤ (Nat.sqrt p + 1) ^ 2 := by
    have : (p : ℝ) ≤ (s + 1) ^ 2 := by nlinarith
    dsimp [s] at this
    exact_mod_cast this
  have hfract : Int.fract u = u - s := by
    change u - (⌊Real.sqrt p⌋ : ℝ) = u - s
    rw [Real.floor_real_sqrt_eq_nat_sqrt, Int.cast_natCast]
  have hA : |((p : ℝ) - s ^ 2) - 2 * u * (u - s)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u - s)]
  have hB : |((s + 1) ^ 2 - (p : ℝ)) - 2 * u * (1 - (u - s))| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (1 - (u - s))]
  have hmin := min_error_le_one hA hB
  rw [← mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * u)] at hmin
  rw [Nat.cast_min, Nat.cast_sub hlow, Nat.cast_sub hupp]
  push_cast
  rw [abs_sub_round_eq_min, hfract]
  exact hmin

private lemma squarePyramidal_linear_error (n : ℕ) :
    |(squarePyramidalSquareDistance n : ℝ) -
      2 * Real.sqrt (squarePyramidalNumber n) *
        (|Real.sqrt (squarePyramidalNumber n) -
          round (Real.sqrt (squarePyramidalNumber n))|)| ≤ 1 :=
  square_distance_linear_error (squarePyramidalNumber n)

private lemma average_linear_error (x : ℝ) (hx : 1 ≤ x) :
    |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) -
      (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        2 * Real.sqrt (squarePyramidalNumber n) *
          (|Real.sqrt (squarePyramidalNumber n) -
            round (Real.sqrt (squarePyramidalNumber n))|)| ≤ 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / x)]
  calc
    (1 / x) * |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((squarePyramidalSquareDistance n : ℝ) -
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|))|
      ≤ (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        |(squarePyramidalSquareDistance n : ℝ) -
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / x) * ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        gcongr with n
        exact squarePyramidal_linear_error n
    _ = (⌊x⌋₊ : ℝ) / x := by simp [Nat.card_Icc, div_eq_mul_inv, mul_comm]
    _ ≤ 1 := (div_le_one hx0).mpr (Nat.floor_le hx0.le)

private lemma squarePyramidal_le_cube (n : ℕ) : squarePyramidalNumber n ≤ n ^ 3 := by
  calc
    squarePyramidalNumber n ≤ ∑ _i ∈ Finset.Icc 1 n, n ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := (Finset.mem_Icc.mp hi).2
      gcongr
    _ = n ^ 3 := by simp [Nat.card_Icc]; ring

private lemma squarePyramidal_root_le (n : ℕ) :
    Real.sqrt (squarePyramidalNumber n) ≤ (n : ℝ) * Real.sqrt n := by
  have hp : (squarePyramidalNumber n : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast squarePyramidal_le_cube n
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (squarePyramidalNumber n))
  have hv : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 3 := by
    rw [mul_pow, hs]
    ring
  nlinarith [Real.sqrt_nonneg (squarePyramidalNumber n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.sqrt_nonneg n)]

private lemma squarePyramidal_root_sum_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.sqrt (squarePyramidalNumber n) ≤
      (N : ℝ) ^ 2 * Real.sqrt N := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) * Real.sqrt N := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      calc
        Real.sqrt (squarePyramidalNumber n) ≤ (n : ℝ) * Real.sqrt n :=
          squarePyramidal_root_le n
        _ ≤ (N : ℝ) * Real.sqrt N := by gcongr
    _ = _ := by simp [Nat.card_Icc]; ring

private noncomputable def root_fourier_coefficient (m : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ((|u - round u| : ℝ) : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)))

private lemma weighted_fourier_error (N H : ℕ) (c : ℤ → ℂ) (C : ℝ)
    (hC : ∀ u : ℝ,
      ‖((|u - round u| : ℝ) : ℂ) - c 0 - ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0,
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))‖ ≤ C / H) :
    ‖(∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          (((|Real.sqrt (squarePyramidalNumber n) -
            round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - c 0)) -
      ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, c m *
        ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (Real.sqrt (squarePyramidalNumber n) : ℂ))‖ ≤
      (C / H) * ∑ n ∈ Finset.Icc 1 N, Real.sqrt (squarePyramidalNumber n) := by
  have heq :
      (∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          (((|Real.sqrt (squarePyramidalNumber n) -
            round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - c 0)) -
        ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, c m *
          ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              (Real.sqrt (squarePyramidalNumber n) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
        (((|Real.sqrt (squarePyramidalNumber n) -
          round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - c 0 -
          ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0,
            c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              (Real.sqrt (squarePyramidalNumber n) : ℂ))) := by
    simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
        ‖(Real.sqrt (squarePyramidalNumber n) : ℂ) *
          (((|Real.sqrt (squarePyramidalNumber n) -
            round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - c 0 -
            ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0,
              c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
                (Real.sqrt (squarePyramidalNumber n) : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.sqrt (squarePyramidalNumber n) * (C / H) := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hC _) (Real.sqrt_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private lemma root_fourier_tail :
    root_fourier_coefficient 0 = (1 / 4 : ℂ) ∧
      ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H → ∀ u : ℝ,
        ‖((|u - round u| : ℝ) : ℂ) - root_fourier_coefficient 0 -
          ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0,
            root_fourier_coefficient m *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))‖ ≤ C / H := by
  obtain ⟨hzero, _, _, _, C, hC⟩ := dist_round_pow_fourier_expansion 1 (by decide)
  refine ⟨?_, C, fun H hH u => ?_⟩
  · convert hzero using 1 <;> norm_num [root_fourier_coefficient]
  · simpa only [root_fourier_coefficient, pow_one] using hC H hH u

private lemma weighted_root_fourier_error :
    ∃ C : ℝ, ∀ N H : ℕ, 1 ≤ H →
      ‖(∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
            (((|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - 1 / 4)) -
        ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, root_fourier_coefficient m *
          ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              (Real.sqrt (squarePyramidalNumber n) : ℂ))‖ ≤
        (C / H) * ((N : ℝ) ^ 2 * Real.sqrt N) := by
  obtain ⟨hzero, C, hC⟩ := root_fourier_tail
  refine ⟨|C|, fun N H hH => ?_⟩
  have hbound := weighted_fourier_error N H root_fourier_coefficient C (hC H hH)
  rw [hzero] at hbound
  calc
    _ ≤ (C / H) * ∑ n ∈ Finset.Icc 1 N, Real.sqrt (squarePyramidalNumber n) := hbound
    _ ≤ (|C| / H) * ∑ n ∈ Finset.Icc 1 N, Real.sqrt (squarePyramidalNumber n) := by
      gcongr
      exact le_abs_self C
    _ ≤ _ := mul_le_mul_of_nonneg_left (squarePyramidal_root_sum_le N) (by positivity)

private lemma average_of_weighted
    (hweighted : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|) -
          x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤ C * x ^ (5 / 4 : ℝ)) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) -
          x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤ C * x ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := hweighted
  refine ⟨C + 1, fun x hx => ?_⟩
  have herror := average_linear_error x hx
  have hmain := hC x hx
  have hp : 1 ≤ x ^ (5 / 4 : ℝ) := Real.one_le_rpow hx (by positivity)
  calc
    _ ≤ |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) -
        (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|)| +
        |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|) -
          x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| := abs_sub_le _ _ _
    _ ≤ 1 + C * x ^ (5 / 4 : ℝ) := add_le_add herror hmain
    _ ≤ (C + 1) * x ^ (5 / 4 : ℝ) := by nlinarith

/-! ### Exponential sums: Kusmin–Landau and a discrete second-derivative test -/

private noncomputable def ephase (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

private lemma norm_ephase (θ : ℝ) : ‖ephase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma ephase_add (a b : ℝ) : ephase (a + b) = ephase a * ephase b := by
  unfold ephase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ephase_intCast (k : ℤ) : ephase k = 1 := by
  unfold ephase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma ephase_neg (θ : ℝ) : ephase (-θ) = (starRingEnd ℂ) (ephase θ) := by
  unfold ephase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma norm_sum_ephase_le_card (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ s, ephase (f n)‖ ≤ s.card := by
  calc ‖∑ n ∈ s, ephase (f n)‖ ≤ ∑ n ∈ s, ‖ephase (f n)‖ := norm_sum_le _ _
    _ = s.card := by simp [norm_ephase]

private noncomputable def kcot (d : ℝ) : ℝ :=
  Real.cos (Real.pi * d) / Real.sin (Real.pi * d)

private noncomputable def kcoef (d : ℝ) : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((-(kcot d) / 2 : ℝ) : ℂ) * Complex.I

private lemma kcoef_mul (d : ℝ) (hs : Real.sin (Real.pi * d) ≠ 0) :
    kcoef d * (ephase d - 1) = 1 := by
  have he : ephase d = ((Real.cos (2 * (Real.pi * d)) : ℝ) : ℂ) +
      ((Real.sin (2 * (Real.pi * d)) : ℝ) : ℂ) * Complex.I := by
    unfold ephase
    rw [show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he, Real.cos_two_mul, Real.sin_two_mul]
  unfold kcoef kcot
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * d)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    field_simp
    ring
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    field_simp
    linear_combination (-(2 : ℝ) * Real.cos (Real.pi * d)) * hsc

private lemma two_mul_le_sin_pi {d δ : ℝ} (hδ : δ ≤ d) (hd : d ≤ 1 - δ) (hδ0 : 0 ≤ δ) :
    2 * δ ≤ Real.sin (Real.pi * d) := by
  have hpi := Real.pi_pos
  rcases le_total d (1 / 2) with h | h
  · have hs := Real.mul_le_sin (x := Real.pi * d) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * d) = 2 * d := by field_simp
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - d)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (1 - d)) = 2 * (1 - d) := by field_simp
    have e2 : Real.sin (Real.pi * (1 - d)) = Real.sin (Real.pi * d) := by
      rw [show Real.pi * (1 - d) = Real.pi - Real.pi * d by ring, Real.sin_pi_sub]
    linarith

private lemma abs_kcot_le {d δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ d) (hd : d ≤ 1 - δ) :
    |kcot d| ≤ 1 / (2 * δ) := by
  have hs := two_mul_le_sin_pi hδ hd hδ0.le
  have hspos : 0 < Real.sin (Real.pi * d) := by linarith
  unfold kcot
  rw [abs_div, abs_of_pos hspos, div_le_div_iff₀ hspos (by positivity)]
  have hc := Real.abs_cos_le_one (Real.pi * d)
  have hc0 := abs_nonneg (Real.cos (Real.pi * d))
  nlinarith

private lemma norm_kcoef_le (d : ℝ) : ‖kcoef d‖ ≤ 1 / 2 + |kcot d| / 2 := by
  unfold kcoef
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_neg]
  norm_num

private lemma norm_kcoef_sub (d1 d2 : ℝ) :
    ‖kcoef d1 - kcoef d2‖ = |kcot d1 - kcot d2| / 2 := by
  have h : kcoef d1 - kcoef d2 = (((kcot d2 - kcot d1) / 2 : ℝ) : ℂ) * Complex.I := by
    unfold kcoef
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_sub_comm]
  norm_num

private lemma kcot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    kcot y ≤ kcot x := by
  have hpi := Real.pi_pos
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  unfold kcot
  rw [div_le_div_iff₀ hsy hsx]
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * y - Real.pi * x)
    (by nlinarith) (by nlinarith)
  rw [Real.sin_sub] at h
  nlinarith

/-- Kusmin–Landau inequality, discrete form. -/
private lemma kusmin_landau (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {lo hi : ℕ}
    (hle : lo ≤ hi)
    (hd : ∀ n, lo ≤ n → n ≤ hi → δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - δ)
    (hmono : ∀ n, lo ≤ n → n < hi → g (n + 1) - g n ≤ g (n + 1 + 1) - g (n + 1)) :
    ‖∑ n ∈ Finset.Icc lo hi, ephase (g n)‖ ≤ 2 / δ := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ → ℝ, d = fun n => g (n + 1) - g n := ⟨_, rfl⟩
  have hdn : ∀ n, g (n + 1) - g n = d n := fun n => by rw [hd_def]
  simp only [hdn] at hd hmono
  have hsin : ∀ n, lo ≤ n → n ≤ hi → Real.sin (Real.pi * d n) ≠ 0 := by
    intro n h1 h2
    have := two_mul_le_sin_pi (hd n h1 h2).1 (hd n h1 h2).2 hδ.le
    have : 0 < Real.sin (Real.pi * d n) := by linarith
    exact this.ne'
  have hstep : ∀ n, lo ≤ n → n ≤ hi →
      ephase (g n) = kcoef (d n) * (ephase (g (n + 1)) - ephase (g n)) := by
    intro n h1 h2
    have hg : g (n + 1) = g n + d n := by rw [← hdn]; ring
    rw [hg, ephase_add]
    calc ephase (g n) = ephase (g n) * (kcoef (d n) * (ephase (d n) - 1)) := by
          rw [kcoef_mul _ (hsin n h1 h2), mul_one]
      _ = _ := by ring
  have key : ∀ b, lo ≤ b → b ≤ hi →
      ‖∑ n ∈ Finset.Icc lo b, ephase (g n) - kcoef (d b) * ephase (g (b + 1))‖ ≤
        ‖kcoef (d lo)‖ + (kcot (d lo) - kcot (d b)) / 2 := by
    intro b hb1
    induction b, hb1 using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Icc_self, Finset.sum_singleton]
      have h := hstep lo le_rfl hle
      have h' : ephase (g lo) - kcoef (d lo) * ephase (g (lo + 1)) =
          -(kcoef (d lo) * ephase (g lo)) := by
        linear_combination h
      rw [h', norm_neg, norm_mul, norm_ephase]
      simp
    | succ b hb ih =>
      intro hb2
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h := hstep (b + 1) (by omega) hb2
      have heq : ∑ n ∈ Finset.Icc lo b, ephase (g n) + ephase (g (b + 1)) -
          kcoef (d (b + 1)) * ephase (g (b + 1 + 1)) =
          (∑ n ∈ Finset.Icc lo b, ephase (g n) - kcoef (d b) * ephase (g (b + 1))) +
          (kcoef (d b) - kcoef (d (b + 1))) * ephase (g (b + 1)) := by
        linear_combination h
      rw [heq]
      have hmon : d b ≤ d (b + 1) := hmono b hb (by omega)
      have hanti : kcot (d (b + 1)) ≤ kcot (d b) :=
        kcot_anti (by linarith [(hd b hb (by omega)).1]) hmon
          (by linarith [(hd (b + 1) (by omega) hb2).2])
      calc _ ≤ ‖∑ n ∈ Finset.Icc lo b, ephase (g n) - kcoef (d b) * ephase (g (b + 1))‖ +
            ‖(kcoef (d b) - kcoef (d (b + 1))) * ephase (g (b + 1))‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, norm_ephase, mul_one, norm_kcoef_sub, abs_of_nonneg (by linarith)]
          linarith
  have hfin := key hi hle le_rfl
  have hlo := hd lo le_rfl hle
  have hhi := hd hi hle le_rfl
  have k1 := abs_kcot_le hδ hlo.1 hlo.2
  have k2 := abs_kcot_le hδ hhi.1 hhi.2
  have c1 := norm_kcoef_le (d lo)
  have c2 := norm_kcoef_le (d hi)
  have hsum : ‖∑ n ∈ Finset.Icc lo hi, ephase (g n)‖ ≤
      ‖∑ n ∈ Finset.Icc lo hi, ephase (g n) - kcoef (d hi) * ephase (g (hi + 1))‖ +
        ‖kcoef (d hi)‖ := by
    calc _ = ‖(∑ n ∈ Finset.Icc lo hi, ephase (g n) - kcoef (d hi) * ephase (g (hi + 1))) +
          kcoef (d hi) * ephase (g (hi + 1))‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul, norm_ephase, mul_one])
  have hinv : 1 / 2 ≤ 1 / (4 * δ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have e1 : 1 / (2 * δ) = 2 * (1 / (4 * δ)) := by field_simp; ring
  have e2 : 2 / δ = 8 * (1 / (4 * δ)) := by field_simp; ring
  have a1 := le_abs_self (kcot (d lo))
  have a2 := neg_abs_le (kcot (d hi))
  linarith

private lemma diff_growth (g : ℕ → ℝ) {a b : ℕ} {lam : ℝ}
    (hdd : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n))
    {i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j < b) :
    lam * ((j : ℝ) - i) ≤ (g (j + 1) - g j) - (g (i + 1) - g i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := hdd j (by omega) (by omega)
    push_cast
    linarith

private lemma diff_mono (g : ℕ → ℝ) {a b : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hdd : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n))
    {i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j < b) :
    g (i + 1) - g i ≤ g (j + 1) - g j := by
  have h := diff_growth g hdd hi hij hj
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : 0 ≤ lam * ((j : ℝ) - i) := mul_nonneg hlam.le (by linarith)
  linarith

private lemma card_band_le (g : ℕ → ℝ) {a b : ℕ} {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hdd : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n))
    (u : ℝ) :
    (((Finset.Ico a b).filter
      (fun n => u ≤ g (n + 1) - g n ∧ g (n + 1) - g n < u + δ)).card : ℝ) ≤ δ / lam + 1 := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.Ico a b).filter
      (fun n => u ≤ g (n + 1) - g n ∧ g (n + 1) - g n < u + δ) := ⟨_, rfl⟩
  rw [← hS]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  have hn0 : S.min' h ∈ S := S.min'_mem h
  have hsub : S ⊆ Finset.Icc (S.min' h) (S.min' h + ⌊δ / lam⌋₊) := by
    intro n hn
    have hle : S.min' h ≤ n := S.min'_le n hn
    have hn0' : S.min' h ∈ (Finset.Ico a b).filter
        (fun n => u ≤ g (n + 1) - g n ∧ g (n + 1) - g n < u + δ) := by rw [← hS]; exact hn0
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn0'
    have hg := diff_growth g hdd hn0'.1.1 hle hn.1.2
    rw [Finset.mem_Icc]
    refine ⟨hle, ?_⟩
    have h1 : lam * ((n : ℝ) - (S.min' h : ℕ)) < δ := by linarith [hn.2.2, hn0'.2.1]
    have h2 : ((n - S.min' h : ℕ) : ℝ) ≤ δ / lam := by
      rw [Nat.cast_sub hle, le_div_iff₀ hlam]
      linarith
    have := Nat.le_floor h2
    omega
  have hcard : (Finset.Icc (S.min' h) (S.min' h + ⌊δ / lam⌋₊)).card = ⌊δ / lam⌋₊ + 1 := by
    rw [Nat.card_Icc]
    omega
  calc (S.card : ℝ) ≤ (Finset.Icc (S.min' h) (S.min' h + ⌊δ / lam⌋₊)).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ⌊δ / lam⌋₊ + 1 := by rw [hcard]; push_cast; ring
    _ ≤ δ / lam + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ δ / lam)]

private lemma good_sum_le (g : ℕ → ℝ) {a b : ℕ} {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hdd : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n))
    (k : ℕ) :
    ‖∑ n ∈ (Finset.Ico a b).filter
      (fun n => (k : ℝ) + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ k + 1 - δ),
        ephase (g n)‖ ≤ 2 / δ := by
  obtain ⟨T, hT⟩ : ∃ T, T = (Finset.Ico a b).filter
      (fun n => (k : ℝ) + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ k + 1 - δ) := ⟨_, rfl⟩
  rw [← hT]
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, norm_zero]
    positivity
  have memT : ∀ n, n ∈ T → n ∈ (Finset.Ico a b).filter
      (fun n => (k : ℝ) + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ k + 1 - δ) := by
    intro n hn
    rw [← hT]
    exact hn
  have hlo := memT _ (T.min'_mem h)
  have hhi := memT _ (T.max'_mem h)
  rw [Finset.mem_filter, Finset.mem_Ico] at hlo hhi
  have hlohi : T.min' h ≤ T.max' h := T.min'_le_max' h
  have hTeq : T = Finset.Icc (T.min' h) (T.max' h) := by
    ext n
    constructor
    · intro hn
      exact Finset.mem_Icc.mpr ⟨T.min'_le n hn, T.le_max' n hn⟩
    · intro hn
      rw [Finset.mem_Icc] at hn
      have m1 := diff_mono g hlam hdd hlo.1.1 hn.1 (by omega)
      have m2 := diff_mono g hlam hdd (by omega) hn.2 hhi.1.2
      rw [hT, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by linarith [hlo.2.1], by linarith [hhi.2.2]⟩
  rw [hTeq]
  have hk : ∀ n : ℕ, ephase (g n - (k : ℝ) * n) = ephase (g n) := by
    intro n
    rw [sub_eq_add_neg, ephase_add]
    have e : -((k : ℝ) * n) = ((-((k * n : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [e, ephase_intCast, mul_one]
  have hdk : ∀ n : ℕ, (g (n + 1) - (k : ℝ) * ((n + 1 : ℕ) : ℝ)) - (g n - (k : ℝ) * n) =
      (g (n + 1) - g n) - k := by
    intro n
    push_cast
    ring
  have hKL := kusmin_landau (fun n => g n - (k : ℝ) * n) hδ hδ2 hlohi ?_ ?_
  · simpa only [hk] using hKL
  · intro n h1 h2
    have hn := memT n (by rw [hTeq]; exact Finset.mem_Icc.mpr ⟨h1, h2⟩)
    rw [Finset.mem_filter] at hn
    rw [hdk]
    constructor <;> linarith [hn.2.1, hn.2.2]
  · intro n h1 h2
    have := hdd n (by omega) (by omega)
    rw [hdk, hdk]
    linarith

/-- A discrete second-derivative test for exponential sums. -/
private lemma second_deriv_test (g : ℕ → ℝ) {a b : ℕ} {lam δ D : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hD : 0 ≤ D)
    (hd0 : ∀ n, a ≤ n → n < b → 0 ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ D)
    (hdd : ∀ n, a ≤ n → n + 1 < b →
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n)) :
    ‖∑ n ∈ Finset.Ico a b, ephase (g n)‖ ≤ (D + 1) * (2 * (δ / lam + 1) + 2 / δ) := by
  have hmaps : ∀ n ∈ Finset.Ico a b, ⌊g (n + 1) - g n⌋₊ ∈ Finset.range (⌊D⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    have := Nat.floor_mono (hd0 n hn.1 hn.2).2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ k ∈ Finset.range (⌊D⌋₊ + 1),
      ‖∑ n ∈ (Finset.Ico a b).filter (fun n => ⌊g (n + 1) - g n⌋₊ = k), ephase (g n)‖ ≤
        2 * (δ / lam + 1) + 2 / δ := by
    intro k _
    obtain ⟨F, hF⟩ : ∃ F, F = (Finset.Ico a b).filter (fun n => ⌊g (n + 1) - g n⌋₊ = k) :=
      ⟨_, rfl⟩
    rw [← hF]
    have hfl : ∀ n ∈ F, (k : ℝ) ≤ g (n + 1) - g n ∧ g (n + 1) - g n < k + 1 := by
      intro n hn
      rw [hF, Finset.mem_filter, Finset.mem_Ico] at hn
      have h0 := (hd0 n hn.1.1 hn.1.2).1
      rw [← hn.2]
      exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
    rw [← Finset.sum_filter_add_sum_filter_not F (fun n => g (n + 1) - g n < k + δ)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (F.filter (fun n => ¬ (g (n + 1) - g n < k + δ)))
      (fun n => (k : ℝ) + 1 - δ < g (n + 1) - g n)]
    have hc1 : ((F.filter (fun n => g (n + 1) - g n < k + δ)).card : ℝ) ≤ δ / lam + 1 := by
      refine le_trans ?_ (card_band_le g hlam hδ.le hdd k)
      exact_mod_cast Finset.card_le_card (fun n hn => by
        rw [Finset.mem_filter] at hn
        have h1 := hfl n hn.1
        rw [hF, Finset.mem_filter] at hn
        rw [Finset.mem_filter]
        exact ⟨hn.1.1, h1.1, hn.2⟩)
    have hc2 : (((F.filter (fun n => ¬ (g (n + 1) - g n < k + δ))).filter
        (fun n => (k : ℝ) + 1 - δ < g (n + 1) - g n)).card : ℝ) ≤ δ / lam + 1 := by
      refine le_trans ?_ (card_band_le g hlam hδ.le hdd ((k : ℝ) + 1 - δ))
      exact_mod_cast Finset.card_le_card (fun n hn => by
        rw [Finset.mem_filter, Finset.mem_filter] at hn
        have h1 := hfl n hn.1.1
        rw [hF, Finset.mem_filter] at hn
        rw [Finset.mem_filter]
        exact ⟨hn.1.1.1, hn.2.le, by push_cast at hn ⊢; linarith [h1.2]⟩)
    have hgood : (F.filter (fun n => ¬ (g (n + 1) - g n < k + δ))).filter
        (fun n => ¬ ((k : ℝ) + 1 - δ < g (n + 1) - g n)) =
        (Finset.Ico a b).filter
          (fun n => (k : ℝ) + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ k + 1 - δ) := by
      ext n
      simp only [hF, Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
        exact ⟨h1, h3, h4⟩
      · rintro ⟨h1, h3, h4⟩
        refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
        rw [Finset.mem_Ico] at h1
        have h0 := (hd0 n h1.1 h1.2).1
        rw [Nat.floor_eq_iff h0]
        constructor <;> linarith
    have hg := good_sum_le g hlam hδ hδ2 hdd k
    rw [← hgood] at hg
    have n1 := norm_sum_ephase_le_card (F.filter (fun n => g (n + 1) - g n < k + δ)) g
    have n2 := norm_sum_ephase_le_card ((F.filter (fun n => ¬ (g (n + 1) - g n < k + δ))).filter
        (fun n => (k : ℝ) + 1 - δ < g (n + 1) - g n)) g
    calc _ ≤ ‖∑ n ∈ F.filter (fun n => g (n + 1) - g n < k + δ), ephase (g n)‖ +
          (‖∑ n ∈ (F.filter (fun n => ¬ (g (n + 1) - g n < k + δ))).filter
            (fun n => (k : ℝ) + 1 - δ < g (n + 1) - g n), ephase (g n)‖ +
          ‖∑ n ∈ (F.filter (fun n => ¬ (g (n + 1) - g n < k + δ))).filter
            (fun n => ¬ ((k : ℝ) + 1 - δ < g (n + 1) - g n)), ephase (g n)‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ _ := by linarith
  calc _ ≤ ∑ _k ∈ Finset.range (⌊D⌋₊ + 1), (2 * (δ / lam + 1) + 2 / δ) :=
        Finset.sum_le_sum hbound
    _ = (⌊D⌋₊ + 1) * (2 * (δ / lam + 1) + 2 / δ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        gcongr
        exact Nat.floor_le hD

/-! ### Differences of square roots of square pyramidal numbers -/

private noncomputable def proot (n : ℕ) : ℝ := Real.sqrt (squarePyramidalNumber n)

private lemma pyr_succ (n : ℕ) :
    squarePyramidalNumber (n + 1) = squarePyramidalNumber n + (n + 1) ^ 2 := by
  unfold squarePyramidalNumber
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma pyr_six (n : ℕ) :
    6 * (squarePyramidalNumber n : ℝ) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [squarePyramidalNumber]
  | succ n ih =>
    rw [pyr_succ]
    push_cast
    linear_combination ih

private lemma proot_sq (n : ℕ) : proot n ^ 2 = squarePyramidalNumber n :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private lemma proot_nonneg (n : ℕ) : 0 ≤ proot n := Real.sqrt_nonneg _

private lemma proot_le_succ (n : ℕ) : proot n ≤ proot (n + 1) := by
  unfold proot
  apply Real.sqrt_le_sqrt
  rw [pyr_succ]
  push_cast
  nlinarith

private lemma second_diff_alg (x P a b c : ℝ) (hx : 10 ≤ x)
    (hP : 6 * P = x * (x + 1) * (2 * x + 1)) (ha2 : a ^ 2 = P) (hb2 : b ^ 2 = P + (x + 1) ^ 2)
    (hc2 : c ^ 2 = P + (x + 1) ^ 2 + (x + 1 + 1) ^ 2) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    1 / (144 * Real.sqrt (x + 3)) ≤ (c - b) - (b - a) := by
  have hPpos : 0 < P := by nlinarith
  have ha : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h] at ha2; nlinarith
  have h3 : (c - a) * (c + a) = (x + 1) ^ 2 + (x + 1 + 1) ^ 2 := by
    linear_combination hc2 - ha2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 * x + 3) * (a + b) - (x + 1) ^ 2 * (c - a) := ⟨_, rfl⟩
  have hYe : ((c - b) - (b - a)) * ((a + b) * (b + c)) = Y := by
    rw [hY]
    linear_combination (a + b) * hc2 - (a + b) * hb2 - (b + c) * hb2 + (b + c) * ha2
  have t1 : 2 * a * (a + b) ≥ 4 * a ^ 2 := by nlinarith
  have t2 : 2 * a * (c - a) ≤ (x + 1) ^ 2 + (x + 1 + 1) ^ 2 := by nlinarith
  have t4 : (2 * x + 3) * (2 * a * (a + b)) ≥ (2 * x + 3) * (4 * a ^ 2) :=
    mul_le_mul_of_nonneg_left t1 (by linarith)
  have t5 : (x + 1) ^ 2 * (2 * a * (c - a)) ≤ (x + 1) ^ 2 * ((x + 1) ^ 2 + (x + 1 + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left t2 (by positivity)
  have ht : 0 ≤ x - 10 := by linarith
  have hq : 0 ≤ x ^ 3 / 2 - 8 / 3 * x ^ 2 - 9 * x - 5 := by
    have e : x ^ 3 / 2 - 8 / 3 * x ^ 2 - 9 * x - 5 = (x - 10) ^ 3 / 2 + 37 / 3 * (x - 10) ^ 2 +
        263 / 3 * (x - 10) + 415 / 3 := by ring
    rw [e]
    have := pow_nonneg ht 3
    have := pow_nonneg ht 2
    linarith
  have hpoly : (2 * x + 3) * (4 * a ^ 2) - (x + 1) ^ 2 * ((x + 1) ^ 2 + (x + 1 + 1) ^ 2) ≥
      (x + 1) * x ^ 3 / 6 := by
    rw [ha2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) hq]
  have h2aY : 2 * a * Y ≥ (x + 1) * x ^ 3 / 6 := by
    have : 2 * a * Y = (2 * x + 3) * (2 * a * (a + b)) - (x + 1) ^ 2 * (2 * a * (c - a)) := by
      rw [hY]; ring
    linarith
  have hpos1 : 0 < (x + 1) * x ^ 3 / 6 := by positivity
  have hYpos : 0 < Y := by
    by_contra hneg
    have : 2 * a * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hprod : 0 < (a + b) * (b + c) := mul_pos (by linarith) (by linarith)
  have hdpos : 0 < (c - b) - (b - a) := by
    by_contra hneg
    have : ((c - b) - (b - a)) * ((a + b) * (b + c)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod.le
    linarith
  have hc8 : 2 * a * ((a + b) * (b + c)) ≤ 8 * c ^ 3 := by
    have e1 : a + b ≤ 2 * c := by linarith
    have e2 : b + c ≤ 2 * c := by linarith
    have e3 : (a + b) * (b + c) ≤ (2 * c) * (2 * c) :=
      mul_le_mul e1 e2 (by linarith) (by linarith)
    have e4 : 2 * a * ((a + b) * (b + c)) ≤ 2 * c * ((2 * c) * (2 * c)) :=
      mul_le_mul (by linarith) e3 hprod.le (by linarith)
    have e5 : 2 * c * ((2 * c) * (2 * c)) = 8 * c ^ 3 := by ring
    linarith
  have hmain : ((c - b) - (b - a)) * (8 * c ^ 3) ≥ (x + 1) * x ^ 3 / 6 := by
    have h1 := mul_le_mul_of_nonneg_left hc8 hdpos.le
    have h2 : ((c - b) - (b - a)) * (2 * a * ((a + b) * (b + c))) = 2 * a * Y := by
      rw [← hYe]; ring
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (x + 3) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs2 : s ^ 2 = x + 3 := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hcs : c ≤ s ^ 3 := by
    have hc0 : 0 ≤ c := by linarith
    have hcsq : c ^ 2 ≤ (s ^ 3) ^ 2 := by
      have : (s ^ 3) ^ 2 = (x + 3) ^ 3 := by rw [← hs2]; ring
      rw [this, hc2]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hcsq
  have hc3 : c ^ 3 ≤ s ^ 9 := by
    have := pow_le_pow_left₀ (by linarith) hcs 3
    rw [← pow_mul] at this
    exact this
  have hx4 : (x + 3) ^ 4 ≤ 3 * ((x + 1) * x ^ 3) := by
    have e : 3 * x ^ 4 - (x + 3) ^ 4 = 2 * (x - 10) ^ 4 + 68 * (x - 10) ^ 3 +
        786 * (x - 10) ^ 2 + 3212 * (x - 10) + 1439 := by ring
    have := pow_nonneg ht 4
    have := pow_nonneg ht 3
    have := pow_nonneg ht 2
    have hx3 : 0 ≤ x ^ 3 := by positivity
    have e2 : 3 * ((x + 1) * x ^ 3) = 3 * x ^ 4 + 3 * x ^ 3 := by ring
    linarith
  have hs8 : s ^ 8 = (x + 3) ^ 4 := by rw [← hs2]; ring
  rw [div_le_iff₀ (by positivity)]
  have key : s ^ 8 ≤ s ^ 8 * (((c - b) - (b - a)) * (144 * s)) := by
    have h1 : ((c - b) - (b - a)) * (8 * c ^ 3) ≤ ((c - b) - (b - a)) * (8 * s ^ 9) :=
      mul_le_mul_of_nonneg_left (by linarith) hdpos.le
    have h2 : s ^ 8 * (((c - b) - (b - a)) * (144 * s)) =
        18 * (((c - b) - (b - a)) * (8 * s ^ 9)) := by ring
    rw [h2]
    linarith
  have hs8pos : 0 < s ^ 8 := by positivity
  by_contra hcon
  push Not at hcon
  have : s ^ 8 * (((c - b) - (b - a)) * (144 * s)) < s ^ 8 * 1 :=
    mul_lt_mul_of_pos_left hcon hs8pos
  linarith

private lemma proot_second_diff (n : ℕ) (hn : 10 ≤ n) :
    1 / (144 * Real.sqrt ((n : ℝ) + 3)) ≤
      (proot (n + 1 + 1) - proot (n + 1)) - (proot (n + 1) - proot n) := by
  have hb2 := proot_sq (n + 1)
  have hc2 := proot_sq (n + 1 + 1)
  rw [pyr_succ] at hb2
  rw [pyr_succ, pyr_succ] at hc2
  push_cast at hb2 hc2
  exact second_diff_alg (n : ℝ) (squarePyramidalNumber n : ℝ) _ _ _ (by exact_mod_cast hn)
    (pyr_six n) (proot_sq n) hb2 hc2 (proot_nonneg n) (proot_le_succ n) (proot_le_succ (n + 1))

private lemma diff_bounds_alg (y P a b : ℝ) (hy : 0 ≤ y)
    (hP : 6 * (P + (y + 1) ^ 2) = (y + 1) * (y + 1 + 1) * (2 * (y + 1) + 1))
    (ha2 : a ^ 2 = P) (hb2 : b ^ 2 = P + (y + 1) ^ 2) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a ≤ b) :
    b - a ≤ 2 * Real.sqrt (y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (y + 1) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq2 : q ^ 2 = y + 1 := by rw [hq]; exact Real.sq_sqrt (by positivity)
  have hbig : (q ^ 3 / 2) ^ 2 ≤ b ^ 2 := by
    have e : (q ^ 3 / 2) ^ 2 = (y + 1) ^ 3 / 4 := by rw [← hq2]; ring
    rw [e, hb2]
    nlinarith
  have hbq : q ^ 3 / 2 ≤ b := le_of_pow_le_pow_left₀ two_ne_zero hb0 hbig
  have hdiff : (b - a) * (b + a) = q ^ 4 := by
    have e : q ^ 4 = (y + 1) ^ 2 := by rw [← hq2]; ring
    rw [e]
    linear_combination hb2 - ha2
  have h1 : (b - a) * (q ^ 3 / 2) ≤ (b - a) * (b + a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hdiff] at h1
  have hq3 : 0 < q ^ 3 := by positivity
  by_contra hcon
  push Not at hcon
  have : 2 * q * (q ^ 3 / 2) < (b - a) * (q ^ 3 / 2) :=
    mul_lt_mul_of_pos_right hcon (by positivity)
  nlinarith

private lemma proot_diff_bounds (n : ℕ) :
    0 ≤ proot (n + 1) - proot n ∧ proot (n + 1) - proot n ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
  have hab := proot_le_succ n
  refine ⟨by linarith, ?_⟩
  have hb2 := proot_sq (n + 1)
  have hP := pyr_six (n + 1)
  rw [pyr_succ] at hb2 hP
  push_cast at hb2 hP
  exact diff_bounds_alg (n : ℝ) (squarePyramidalNumber n : ℝ) _ _ (Nat.cast_nonneg n) hP
    (proot_sq n) hb2 (proot_nonneg n) (proot_nonneg (n + 1)) hab

/-- The exponential sum `∑ e(m √P_n)` is `O(√m K^{3/4})`. -/
private lemma expsum_bound (m : ℕ) (hm : 1 ≤ m) (K : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 K, ephase (m * proot n)‖ ≤
      160 * Real.sqrt m * Real.sqrt (Real.sqrt ((K : ℝ) + 3)) ^ 3 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.sqrt m := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (Real.sqrt ((K : ℝ) + 3)) := ⟨_, rfl⟩
  rw [← hμ, ← ht]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ2 : μ ^ 2 = m := by rw [hμ]; exact Real.sq_sqrt (by linarith)
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ1 : 1 ≤ μ := by nlinarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht2 : t ^ 2 = Real.sqrt ((K : ℝ) + 3) := by
    rw [ht]; exact Real.sq_sqrt (by positivity)
  have ht4 : t ^ 4 = (K : ℝ) + 3 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; exact Real.sq_sqrt (by positivity)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    have : t ^ 4 < 1 := by
      have h1 : t ^ 2 < 1 := by nlinarith
      nlinarith
    linarith
  have hμt1 : 1 ≤ μ * t ^ 3 := by
    have : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    nlinarith
  have htriv : ‖∑ n ∈ Finset.Icc 1 K, ephase (m * proot n)‖ ≤ K := by
    have := norm_sum_ephase_le_card (Finset.Icc 1 K) (fun n => m * proot n)
    simpa using this
  rcases lt_or_ge K (m ^ 2) with hKm | hKm
  · -- large frequency: trivial bound
    have hKm' : (K : ℝ) ≤ m ^ 2 := by exact_mod_cast hKm.le
    have h4 : (K : ℝ) ^ 4 ≤ (μ * t ^ 3) ^ 4 := by
      have e : (μ * t ^ 3) ^ 4 = (m : ℝ) ^ 2 * ((K : ℝ) + 3) ^ 3 := by
        rw [← hμ2, ← ht4]; ring
      rw [e]
      have : (K : ℝ) ^ 3 ≤ ((K : ℝ) + 3) ^ 3 := pow_le_pow_left₀ hK0 (by linarith) 3
      calc (K : ℝ) ^ 4 = K * K ^ 3 := by ring
        _ ≤ (m : ℝ) ^ 2 * ((K : ℝ) + 3) ^ 3 :=
          mul_le_mul hKm' this (by positivity) (by positivity)
    have hle := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    nlinarith
  have hKm' : (m : ℝ) ^ 2 ≤ K := by exact_mod_cast hKm
  have hμt : μ ≤ t := by
    have : μ ^ 4 ≤ t ^ 4 := by
      rw [ht4, show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ2]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) ht0 this
  rcases lt_or_ge K 10 with hK10 | hK10
  · have : (K : ℝ) ≤ 10 := by exact_mod_cast hK10.le
    nlinarith
  -- split off the first nine terms
  have hsplit : ∑ n ∈ Finset.Icc 1 K, ephase (m * proot n) =
      ∑ n ∈ Finset.Ico 1 10, ephase (m * proot n) +
        ∑ n ∈ Finset.Ico 10 (K + 1), ephase (m * proot n) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_consecutive _ (by norm_num) (by omega)]
  have hfirst : ‖∑ n ∈ Finset.Ico 1 10, ephase (m * proot n)‖ ≤ 9 := by
    have := norm_sum_ephase_le_card (Finset.Ico 1 10) (fun n => m * proot n)
    simpa using this
  have hlam : 0 < μ ^ 2 / (144 * t ^ 2) := by positivity
  have hδ : 0 < μ / (12 * t) := by positivity
  have hδ2 : μ / (12 * t) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsec := second_deriv_test (fun n => (m : ℝ) * proot n) (a := 10) (b := K + 1)
    hlam hδ hδ2 (D := 2 * μ ^ 2 * t ^ 2) (by positivity) ?_ ?_
  · rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have e1 : μ / (12 * t) / (μ ^ 2 / (144 * t ^ 2)) = 12 * (t / μ) := by
      field_simp
      ring
    have e2 : 2 / (μ / (12 * t)) = 24 * (t / μ) := by
      field_simp
      ring
    rw [e1, e2] at hsec
    obtain ⟨w, hw⟩ : ∃ w, w = t / μ := ⟨_, rfl⟩
    rw [← hw] at hsec
    have hμw : μ * w = t := by rw [hw]; field_simp
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have hwt : w ≤ t := by rw [hw, div_le_iff₀ (by positivity)]; nlinarith
    have hexp : (2 * μ ^ 2 * t ^ 2 + 1) * (2 * (12 * w + 1) + 24 * w) =
        96 * (μ * t ^ 3) + 4 * μ ^ 2 * t ^ 2 + 48 * w + 2 := by
      rw [← hμw]; ring
    have b1 : μ ^ 2 * t ^ 2 ≤ μ * t ^ 3 := by
      have : μ * (μ * t ^ 2) ≤ t * (μ * t ^ 2) := mul_le_mul_of_nonneg_right hμt (by positivity)
      nlinarith
    have b2 : w ≤ μ * t ^ 3 := by nlinarith [one_le_pow₀ ht1 (n := 3)]
    have hsec' : ‖∑ n ∈ Finset.Ico 10 (K + 1), ephase (m * proot n)‖ ≤
        (2 * μ ^ 2 * t ^ 2 + 1) * (2 * (12 * w + 1) + 24 * w) := hsec
    rw [hexp] at hsec'
    nlinarith
  · intro n h1 h2
    have hb := proot_diff_bounds n
    have hn1 : Real.sqrt ((n : ℝ) + 1) ≤ t ^ 2 := by
      rw [ht2]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) ≤ K := by exact_mod_cast (by omega : n ≤ K)
      linarith
    have e : (m : ℝ) * proot (n + 1) - m * proot n = μ ^ 2 * (proot (n + 1) - proot n) := by
      rw [hμ2]; ring
    rw [e]
    constructor
    · exact mul_nonneg (by positivity) hb.1
    · have := mul_le_mul_of_nonneg_left (hb.2.trans (by linarith : 2 * Real.sqrt ((n : ℝ) + 1)
        ≤ 2 * t ^ 2)) (sq_nonneg μ)
      linarith
  · intro n h1 h2
    have hs := proot_second_diff n h1
    have hn3 : Real.sqrt ((n : ℝ) + 3) ≤ t ^ 2 := by
      rw [ht2]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) ≤ K := by exact_mod_cast (by omega : n ≤ K)
      linarith
    have hn3pos : 0 < Real.sqrt ((n : ℝ) + 3) := by positivity
    have hinv : 1 / (144 * t ^ 2) ≤ 1 / (144 * Real.sqrt ((n : ℝ) + 3)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have e : ((m : ℝ) * proot (n + 1 + 1) - m * proot (n + 1)) - (m * proot (n + 1) - m * proot n)
        = μ ^ 2 * ((proot (n + 1 + 1) - proot (n + 1)) - (proot (n + 1) - proot n)) := by
      rw [hμ2]; ring
    rw [e]
    have e2 : μ ^ 2 / (144 * t ^ 2) = μ ^ 2 * (1 / (144 * t ^ 2)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (hinv.trans hs) (sq_nonneg μ)

/-! ### Partial summation and the error term -/

private lemma partial_summation (z : ℕ → ℂ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hmono : ∀ n, w n ≤ w (n + 1)) (B : ℝ) (N : ℕ)
    (hB : ∀ K, K ≤ N → ‖∑ n ∈ Finset.Icc 1 K, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * z n‖ ≤ 2 * w N * B := by
  have hB0 : 0 ≤ B := by
    have h := hB 0 (Nat.zero_le _)
    simpa using h
  have key : ∀ K, K ≤ N → ‖∑ n ∈ Finset.Icc 1 K, (w n : ℂ) * z n -
      (w K : ℂ) * ∑ n ∈ Finset.Icc 1 K, z n‖ ≤ (w K - w 0) * B := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have heq : ∑ n ∈ Finset.Icc 1 K, (w n : ℂ) * z n + (w (K + 1) : ℂ) * z (K + 1) -
          (w (K + 1) : ℂ) * (∑ n ∈ Finset.Icc 1 K, z n + z (K + 1)) =
          (∑ n ∈ Finset.Icc 1 K, (w n : ℂ) * z n - (w K : ℂ) * ∑ n ∈ Finset.Icc 1 K, z n) +
          ((w K - w (K + 1) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 K, z n := by
        push_cast
        ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      have hm := hmono K
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h1 := hB K (by omega)
      have h2 : -(w K - w (K + 1)) * ‖∑ n ∈ Finset.Icc 1 K, z n‖ ≤ (w (K + 1) - w K) * B := by
        rw [neg_sub]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
  have hN := key N le_rfl
  have hSN := hB N le_rfl
  calc ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * z n‖ =
      ‖(∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * z n - (w N : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n) +
        (w N : ℂ) * ∑ n ∈ Finset.Icc 1 N, z n‖ := by rw [sub_add_cancel]
    _ ≤ (w N - w 0) * B + w N * B := by
        refine (norm_add_le _ _).trans (add_le_add hN ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 N)]
        exact mul_le_mul_of_nonneg_left hSN (hw0 N)
    _ ≤ 2 * w N * B := by nlinarith [mul_nonneg (hw0 0) hB0]

private lemma ephase_cexp (m : ℤ) (r : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ)) = ephase ((m : ℝ) * r) := by
  unfold ephase
  congr 1
  push_cast
  ring

private lemma expsum_bound_int (m : ℤ) (hm : m ≠ 0) (K : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 K, ephase ((m : ℝ) * proot n)‖ ≤
      160 * Real.sqrt |(m : ℝ)| * Real.sqrt (Real.sqrt ((K : ℝ) + 3)) ^ 3 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (by rw [h]; rfl) hm
      · exact h
    have e : |((k : ℤ) : ℝ)| = (k : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [e]
    simpa only [Int.cast_natCast] using expsum_bound k hk K
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (by rw [h]; rfl) hm
      · exact h
    have e : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [e]
    have e2 : ∀ n, ephase (((-(k : ℤ) : ℤ) : ℝ) * proot n) =
        (starRingEnd ℂ) (ephase ((k : ℝ) * proot n)) := by
      intro n
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, ephase_neg]
    simp only [e2]
    rw [← map_sum, Complex.norm_conj]
    exact expsum_bound k hk K

private lemma root_fourier_coeff_bound :
    ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → ‖root_fourier_coefficient m‖ ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨_, ⟨C, hC⟩, _⟩ := dist_round_pow_fourier_expansion 1 (by decide)
  exact ⟨C, fun m hm => by simpa only [root_fourier_coefficient, pow_one] using hC m hm⟩

private lemma sqrt_div_sq_eq_rpow {y : ℝ} (hy : 0 < y) :
    Real.sqrt y / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy]
  norm_num

private lemma sqrt_sqrt_mono {u v : ℝ} (h : u ≤ v) :
    Real.sqrt (Real.sqrt u) ≤ Real.sqrt (Real.sqrt v) :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

private lemma error_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ Finset.Icc 1 N, proot n * (|proot n - round (proot n)| - 1 / 4)| ≤
      C * ((N : ℝ) * Real.sqrt N) * Real.sqrt (Real.sqrt ((N : ℝ) + 3)) ^ 3 := by
  obtain ⟨C, hC⟩ := weighted_root_fourier_error
  obtain ⟨C0, hC0⟩ := root_fourier_coeff_bound
  have hsum : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(3 / 2 : ℝ))) :=
    Real.summable_abs_int_rpow (by norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑' m : ℤ, |(m : ℝ)| ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact tsum_nonneg (fun m => by positivity)
  refine ⟨|C| + 320 * |C0| * Z, by positivity, fun N => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (Real.sqrt ((N : ℝ) + 3)) := ⟨_, rfl⟩
  rw [← ht]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht4 : t ^ 4 = (N : ℝ) + 3 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    have h1 : t ^ 2 < 1 := by nlinarith
    have h2 : t ^ 4 < 1 := by nlinarith
    linarith
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌈t⌉₊ := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; exact Nat.one_le_ceil_iff.mpr (by linarith)
  have htH : t ≤ H := by rw [hH]; exact Nat.le_ceil t
  have hfour := hC N H hH1
  have hcast : (∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
      (((|Real.sqrt (squarePyramidalNumber n) -
        round (Real.sqrt (squarePyramidalNumber n))| : ℝ) : ℂ) - 1 / 4)) =
      ((∑ n ∈ Finset.Icc 1 N, proot n * (|proot n - round (proot n)| - 1 / 4) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast] at hfour
  have hX0 : 0 ≤ (N : ℝ) * Real.sqrt N := by positivity
  have hrootN : proot N ≤ (N : ℝ) * Real.sqrt N := squarePyramidal_root_le N
  have hT : ∀ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0,
      ‖root_fourier_coefficient m * ∑ n ∈ Finset.Icc 1 N,
          (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (Real.sqrt (squarePyramidalNumber n) : ℂ))‖ ≤
        |(m : ℝ)| ^ (-(3 / 2 : ℝ)) * (320 * |C0| * ((N : ℝ) * Real.sqrt N) * t ^ 3) := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hTe : ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (Real.sqrt (squarePyramidalNumber n) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, ((proot n : ℝ) : ℂ) * ephase ((m : ℝ) * proot n) :=
      Finset.sum_congr rfl (fun n _ => by rw [ephase_cexp]; rfl)
    have hps := partial_summation (fun n => ephase ((m : ℝ) * proot n)) proot proot_nonneg
      proot_le_succ (160 * Real.sqrt |(m : ℝ)| * t ^ 3) N (fun K hK => by
        refine (expsum_bound_int m hm0 K).trans ?_
        have hKt : Real.sqrt (Real.sqrt ((K : ℝ) + 3)) ≤ t := by
          rw [ht]
          apply sqrt_sqrt_mono
          have : (K : ℝ) ≤ N := by exact_mod_cast hK
          linarith
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKt 3
        exact mul_le_mul_of_nonneg_left this (by positivity))
    rw [norm_mul, hTe]
    have hmabs : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
    have hc : ‖root_fourier_coefficient m‖ ≤ |C0| / |(m : ℝ)| ^ 2 := by
      refine (hC0 m hm0).trans ?_
      rw [sq_abs]
      exact div_le_div_of_nonneg_right (le_abs_self C0) (sq_nonneg _)
    have hps' : ‖∑ n ∈ Finset.Icc 1 N, ((proot n : ℝ) : ℂ) * ephase ((m : ℝ) * proot n)‖ ≤
        2 * ((N : ℝ) * Real.sqrt N) * (160 * Real.sqrt |(m : ℝ)| * t ^ 3) := by
      refine hps.trans ?_
      have : 0 ≤ 160 * Real.sqrt |(m : ℝ)| * t ^ 3 := by positivity
      nlinarith
    calc _ ≤ (|C0| / |(m : ℝ)| ^ 2) *
          (2 * ((N : ℝ) * Real.sqrt N) * (160 * Real.sqrt |(m : ℝ)| * t ^ 3)) :=
          mul_le_mul hc hps' (norm_nonneg _) (by positivity)
      _ = (Real.sqrt |(m : ℝ)| / |(m : ℝ)| ^ 2) *
          (320 * |C0| * ((N : ℝ) * Real.sqrt N) * t ^ 3) := by
          field_simp
          ring
      _ = _ := by rw [sqrt_div_sq_eq_rpow hmabs]
  have hYbound : ‖∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, root_fourier_coefficient m *
        ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (Real.sqrt (squarePyramidalNumber n) : ℂ))‖ ≤
      Z * (320 * |C0| * ((N : ℝ) * Real.sqrt N) * t ^ 3) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hT).trans ?_)
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hZ]
    exact hsum.sum_le_tsum _ (fun m _ => by positivity)
  have hFbound : (C / H) * ((N : ℝ) ^ 2 * Real.sqrt N) ≤
      |C| * ((N : ℝ) * Real.sqrt N) * t ^ 3 := by
    have htpos : 0 < t := by linarith
    have h1 : C / H ≤ |C| / t := by
      calc C / H ≤ |C| / H := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| / t := div_le_div_of_nonneg_left (abs_nonneg C) htpos htH
    have h2 : 0 ≤ (N : ℝ) ^ 2 * Real.sqrt N := by positivity
    have h3 : |C| / t * ((N : ℝ) ^ 2 * Real.sqrt N) ≤ |C| * ((N : ℝ) * Real.sqrt N) * t ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ htpos]
      have hNt : (N : ℝ) ≤ t ^ 4 := by linarith
      have : (N : ℝ) ^ 2 * Real.sqrt N ≤ ((N : ℝ) * Real.sqrt N) * t ^ 4 := by
        have e : (N : ℝ) ^ 2 * Real.sqrt N = ((N : ℝ) * Real.sqrt N) * N := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hNt hX0
      have e2 : |C| * ((N : ℝ) * Real.sqrt N) * t ^ 3 * t =
          |C| * (((N : ℝ) * Real.sqrt N) * t ^ 4) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg C)
    exact (mul_le_mul_of_nonneg_right h1 h2).trans h3
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ n ∈ Finset.Icc 1 N, proot n * (|proot n - round (proot n)| - 1 / 4) :=
    ⟨_, rfl⟩
  rw [← hE] at hfour ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ m ∈ (Finset.Icc (-(H : ℤ)) H).erase 0, root_fourier_coefficient m *
        ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (squarePyramidalNumber n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (Real.sqrt (squarePyramidalNumber n) : ℂ)) := ⟨_, rfl⟩
  rw [← hY] at hfour hYbound
  have habs : |E| = ‖((E : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖((E : ℝ) : ℂ)‖ ≤ ‖((E : ℝ) : ℂ) - Y‖ + ‖Y‖ := by
    calc ‖((E : ℝ) : ℂ)‖ = ‖(((E : ℝ) : ℂ) - Y) + Y‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [habs]
  nlinarith

/-! ### The main term -/

private lemma sum_n_sqrt_bounds (N : ℕ) :
    2 / 5 * ((N : ℝ) ^ 2 * Real.sqrt N) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n ∧
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n ≤
        2 / 5 * ((N : ℝ) ^ 2 * Real.sqrt N) + N * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt N := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt ((N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← ha] at ih
    rw [← hb]
    have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
    have ha2 : a ^ 2 = N := by rw [ha]; exact Real.sq_sqrt (Nat.cast_nonneg _)
    have hb2 : b ^ 2 = ((N + 1 : ℕ) : ℝ) := by rw [hb]; exact Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hb2]
    rw [← ha2] at ih
    push_cast at hb2
    have hprod : (b - a) * (b + a) = 1 := by linear_combination hb2 - ha2
    have hab : a ≤ b := by nlinarith
    have hba : 0 ≤ b - a := by linarith
    have k1 : 2 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) ≤
        5 * b ^ 3 * (b + a) := by
      have := mul_nonneg hba (by positivity : 0 ≤ 3 * b ^ 3 + 6 * b ^ 2 * a + 4 * b * a ^ 2 +
        2 * a ^ 3)
      nlinarith
    have k2 : 5 * a ^ 3 * (b + a) ≤
        2 * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by
      have := mul_nonneg hba (by positivity : 0 ≤ 2 * b ^ 3 + 4 * b ^ 2 * a + 6 * b * a ^ 2 +
        3 * a ^ 3)
      nlinarith
    have e : b ^ 5 - a ^ 5 = (b - a) * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by
      ring
    have u1 : 2 * (b ^ 5 - a ^ 5) ≤ 5 * b ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left k1 hba
      have h2 : (b - a) * (5 * b ^ 3 * (b + a)) = 5 * b ^ 3 := by
        linear_combination (5 * b ^ 3) * hprod
      rw [e]
      linarith
    have u2 : 5 * a ^ 3 ≤ 2 * (b ^ 5 - a ^ 5) := by
      have h1 := mul_le_mul_of_nonneg_left k2 hba
      have h2 : (b - a) * (5 * a ^ 3 * (b + a)) = 5 * a ^ 3 := by
        linear_combination (5 * a ^ 3) * hprod
      rw [e]
      linarith
    have p1 : (a ^ 2) ^ 2 * a = a ^ 5 := by ring
    have p2 : (b ^ 2) ^ 2 * b = b ^ 5 := by ring
    have p3 : a ^ 2 * a = a ^ 3 := by ring
    have p4 : b ^ 2 * b = b ^ 3 := by ring
    rw [p1, p3] at ih
    rw [p2, p4]
    constructor <;> linarith [ih.1, ih.2]

private lemma proot_bounds (n : ℕ) :
    (n : ℝ) * Real.sqrt n / Real.sqrt 3 ≤ proot n ∧
      proot n ≤ (n : ℝ) * Real.sqrt n / Real.sqrt 3 + Real.sqrt n := by
  have hP := pyr_six n
  have hv2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hw2 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hw0 : 0 < Real.sqrt 3 := by positivity
  have hw2le : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hv0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlow0 : 0 ≤ (n : ℝ) * Real.sqrt n / Real.sqrt 3 := by positivity
  have hsq : ((n : ℝ) * Real.sqrt n / Real.sqrt 3) ^ 2 = (n : ℝ) ^ 3 / 3 := by
    rw [div_pow, mul_pow, hv2, hw2]
    ring
  constructor
  · unfold proot
    rw [← Real.sqrt_sq hlow0]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    nlinarith
  · unfold proot
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * Real.sqrt n / Real.sqrt 3 + Real.sqrt n)]
    apply Real.sqrt_le_sqrt
    have e : ((n : ℝ) * Real.sqrt n / Real.sqrt 3 + Real.sqrt n) ^ 2 =
        (n : ℝ) ^ 3 / 3 + 2 * (n : ℝ) ^ 2 / Real.sqrt 3 + n := by
      have : ((n : ℝ) * Real.sqrt n / Real.sqrt 3 + Real.sqrt n) ^ 2 =
          ((n : ℝ) * Real.sqrt n / Real.sqrt 3) ^ 2 +
            2 * ((n : ℝ) * Real.sqrt n ^ 2 / Real.sqrt 3) + Real.sqrt n ^ 2 := by ring
      rw [this, hsq, hv2]
      ring
    rw [e]
    have h2 : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 / Real.sqrt 3 := by
      rw [le_div_iff₀ hw0]
      nlinarith [sq_nonneg (n : ℝ)]
    nlinarith

private lemma main_term (N : ℕ) :
    |(1 / 2) * ∑ n ∈ Finset.Icc 1 N, proot n - (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3)| ≤
      (N : ℝ) * Real.sqrt N := by
  obtain ⟨hL1, hL2⟩ := sum_n_sqrt_bounds N
  have hw0 : 0 < Real.sqrt 3 := by positivity
  have hw1 : 1 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hlow : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n) / Real.sqrt 3 ≤
      ∑ n ∈ Finset.Icc 1 N, proot n := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun n _ => (proot_bounds n).1)
  have hsqrt : ∑ n ∈ Finset.Icc 1 N, Real.sqrt n ≤ (N : ℝ) * Real.sqrt N := by
    calc ∑ n ∈ Finset.Icc 1 N, Real.sqrt n ≤ ∑ _n ∈ Finset.Icc 1 N, Real.sqrt N :=
          Finset.sum_le_sum (fun n hn => Real.sqrt_le_sqrt (by
            exact_mod_cast (Finset.mem_Icc.mp hn).2))
      _ = (N : ℝ) * Real.sqrt N := by simp
  have hup : ∑ n ∈ Finset.Icc 1 N, proot n ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n) / Real.sqrt 3 + (N : ℝ) * Real.sqrt N := by
    calc ∑ n ∈ Finset.Icc 1 N, proot n ≤
        ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) * Real.sqrt n / Real.sqrt 3 + Real.sqrt n) :=
          Finset.sum_le_sum (fun n _ => (proot_bounds n).2)
      _ = (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n) / Real.sqrt 3 +
          ∑ n ∈ Finset.Icc 1 N, Real.sqrt n := by rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ _ := by linarith
  have hX0 : 0 ≤ (N : ℝ) * Real.sqrt N := by positivity
  have hd1 : 2 / 5 * ((N : ℝ) ^ 2 * Real.sqrt N) / Real.sqrt 3 ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n) / Real.sqrt 3 :=
    div_le_div_of_nonneg_right hL1 hw0.le
  have hd2 : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sqrt n) / Real.sqrt 3 ≤
      2 / 5 * ((N : ℝ) ^ 2 * Real.sqrt N) / Real.sqrt 3 + (N : ℝ) * Real.sqrt N := by
    have h := div_le_div_of_nonneg_right hL2 hw0.le
    have h2 : (N : ℝ) * Real.sqrt N / Real.sqrt 3 ≤ (N : ℝ) * Real.sqrt N :=
      div_le_self hX0 hw1
    rw [add_div] at h
    linarith
  have e : (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3) =
      1 / 2 * (2 / 5 * ((N : ℝ) ^ 2 * Real.sqrt N) / Real.sqrt 3) := by
    field_simp
  rw [e, abs_le]
  constructor <;> linarith

private lemma pow_five_diff {p r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hp : 1 ≤ p)
    (h : p ^ 2 - r ^ 2 ≤ 1) : p ^ 5 - r ^ 5 ≤ 5 * p ^ 3 := by
  have hpr : 0 ≤ p - r := by linarith
  have e : p ^ 5 - r ^ 5 = (p - r) * (p ^ 4 + p ^ 3 * r + p ^ 2 * r ^ 2 + p * r ^ 3 + r ^ 4) := by
    ring
  have h1 : p ^ 4 + p ^ 3 * r + p ^ 2 * r ^ 2 + p * r ^ 3 + r ^ 4 ≤ 5 * p ^ 4 := by
    have a1 : p ^ 3 * r ≤ p ^ 4 := by
      have := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ p ^ 3)
      nlinarith
    have a2 : p ^ 2 * r ^ 2 ≤ p ^ 4 := by
      have := pow_le_pow_left₀ hr hrp 2
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p ^ 2)
      nlinarith
    have a3 : p * r ^ 3 ≤ p ^ 4 := by
      have := pow_le_pow_left₀ hr hrp 3
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p)
      nlinarith
    have a4 : r ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ hr hrp 4
    linarith
  have h2 : (p - r) * p ≤ 1 := by nlinarith
  rw [e]
  calc (p - r) * (p ^ 4 + p ^ 3 * r + p ^ 2 * r ^ 2 + p * r ^ 3 + r ^ 4) ≤
      (p - r) * (5 * p ^ 4) := mul_le_mul_of_nonneg_left h1 hpr
    _ = 5 * p ^ 3 * ((p - r) * p) := by ring
    _ ≤ 5 * p ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 5 * p ^ 3 := by ring

private lemma weighted_average_bound :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          2 * Real.sqrt (squarePyramidalNumber n) *
            (|Real.sqrt (squarePyramidalNumber n) -
              round (Real.sqrt (squarePyramidalNumber n))|) -
          x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤ C * x ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := error_bound
  refine ⟨2 + 16 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hN]
  have hNx : (N : ℝ) ≤ x := by rw [hN]; exact Nat.floor_le hx0.le
  have hxN : x < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one x
  have hsplit : ∑ n ∈ Finset.Icc 1 N, 2 * Real.sqrt (squarePyramidalNumber n) *
      (|Real.sqrt (squarePyramidalNumber n) - round (Real.sqrt (squarePyramidalNumber n))|) =
      (1 / 2) * ∑ n ∈ Finset.Icc 1 N, proot n +
        2 * ∑ n ∈ Finset.Icc 1 N, proot n * (|proot n - round (proot n)| - 1 / 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold proot
    ring
  rw [hsplit]
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : q ^ 2 = Real.sqrt x := by rw [hq]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = x := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]; exact Real.sq_sqrt hx0.le
  have hq1 : 1 ≤ q := by
    by_contra hcon
    push Not at hcon
    have h1 : q ^ 2 < 1 := by nlinarith
    have h2 : q ^ 4 < 1 := by nlinarith
    linarith
  have h32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h54 : x ^ (5 / 4 : ℝ) = q ^ 5 := by
    rw [hq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hx0.le]
    norm_num
  rw [h32, h54]
  -- notation
  obtain ⟨M, hM⟩ : ∃ M, M = (1 / 2) * ∑ n ∈ Finset.Icc 1 N, proot n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ n ∈ Finset.Icc 1 N, proot n * (|proot n - round (proot n)| - 1 / 4) :=
    ⟨_, rfl⟩
  rw [← hM, ← hE]
  have hA1 := main_term N
  rw [← hM] at hA1
  have hA2 := hC N
  rw [← hE] at hA2
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (Real.sqrt ((N : ℝ) + 3)) := ⟨_, rfl⟩
  rw [← ht] at hA2
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht2q : t ≤ 2 * q := by
    have h4 : t ^ 4 ≤ (2 * q) ^ 4 := by
      have e : t ^ 4 = (N : ℝ) + 3 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      rw [e, mul_pow, hq4]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have ht3 : t ^ 3 ≤ 8 * q ^ 3 := by
    have := pow_le_pow_left₀ ht0 ht2q 3
    linarith [show (2 * q) ^ 3 = 8 * q ^ 3 by ring]
  -- basic size facts
  have hsx : Real.sqrt x = q ^ 2 := hq2.symm
  have hsN : Real.sqrt N ≤ Real.sqrt x := Real.sqrt_le_sqrt hNx
  have hsN0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNN : (N : ℝ) * Real.sqrt N ≤ x * Real.sqrt x :=
    mul_le_mul hNx hsN hsN0 hx0.le
  have hw0 : 0 < Real.sqrt 3 := by positivity
  have hw1 : 1 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  -- the three error pieces
  have hB1 : |M - (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3)| / x ≤ q ^ 2 := by
    rw [div_le_iff₀ hx0]
    have : x * Real.sqrt x = q ^ 2 * x := by rw [hsx]; ring
    linarith
  have hB2 : 2 * |E| / x ≤ 16 * C * q ^ 5 := by
    rw [div_le_iff₀ hx0]
    have h1 : 2 * |E| ≤ 2 * (C * (x * Real.sqrt x) * t ^ 3) := by
      have : C * ((N : ℝ) * Real.sqrt N) * t ^ 3 ≤ C * (x * Real.sqrt x) * t ^ 3 := by
        have := mul_le_mul_of_nonneg_left hNN hC0
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have h2 : C * (x * Real.sqrt x) * t ^ 3 ≤ C * (x * Real.sqrt x) * (8 * q ^ 3) :=
      mul_le_mul_of_nonneg_left ht3 (by positivity)
    have e : 2 * (C * (x * Real.sqrt x) * (8 * q ^ 3)) = 16 * C * q ^ 5 * x := by
      rw [hsx]; ring
    linarith
  have hB3 : |(N : ℝ) ^ 2 * Real.sqrt N - x ^ 2 * Real.sqrt x| ≤ 5 * (x * Real.sqrt x) := by
    have hp1 : 1 ≤ Real.sqrt x := by rw [hsx]; nlinarith
    have hpx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hpN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN0
    have hd := pow_five_diff hsN0 hsN hp1 (by rw [hpx, hpN]; linarith)
    have e1 : (N : ℝ) ^ 2 * Real.sqrt N = Real.sqrt N ^ 5 := by
      rw [show Real.sqrt (N : ℝ) ^ 5 = (Real.sqrt N ^ 2) ^ 2 * Real.sqrt N by ring, hpN]
    have e2 : x ^ 2 * Real.sqrt x = Real.sqrt x ^ 5 := by
      rw [show Real.sqrt x ^ 5 = (Real.sqrt x ^ 2) ^ 2 * Real.sqrt x by ring, hpx]
    have e3 : x * Real.sqrt x = Real.sqrt x ^ 3 := by
      rw [show Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x by ring, hpx]
    have h5 : Real.sqrt (N : ℝ) ^ 5 ≤ Real.sqrt x ^ 5 := pow_le_pow_left₀ hsN0 hsN 5
    rw [e1, e2, e3, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hd
  have hB3' : |(N : ℝ) ^ 2 * Real.sqrt N - x ^ 2 * Real.sqrt x| / (5 * Real.sqrt 3 * x) ≤
      q ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 5 * (x * Real.sqrt x) ≤ q ^ 2 * (5 * Real.sqrt 3 * x) := by
      rw [hsx]
      have : 0 ≤ q ^ 2 * x := by positivity
      nlinarith
    linarith
  have hdecomp : 1 / x * (M + 2 * E) - x * Real.sqrt x / (5 * Real.sqrt 3) =
      (M - (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3)) / x + 2 * E / x +
        ((N : ℝ) ^ 2 * Real.sqrt N - x ^ 2 * Real.sqrt x) / (5 * Real.sqrt 3 * x) := by
    field_simp
    ring
  rw [hdecomp]
  have hq25 : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ hq1 (by norm_num)
  calc _ ≤ |(M - (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3)) / x| + |2 * E / x| +
        |((N : ℝ) ^ 2 * Real.sqrt N - x ^ 2 * Real.sqrt x) / (5 * Real.sqrt 3 * x)| :=
        abs_add_three _ _ _
    _ = |M - (N : ℝ) ^ 2 * Real.sqrt N / (5 * Real.sqrt 3)| / x + 2 * |E| / x +
        |(N : ℝ) ^ 2 * Real.sqrt N - x ^ 2 * Real.sqrt x| / (5 * Real.sqrt 3 * x) := by
        rw [abs_div, abs_div, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos (by positivity :
          (0 : ℝ) < 5 * Real.sqrt 3 * x)]
        norm_num
    _ ≤ q ^ 2 + 16 * C * q ^ 5 + q ^ 2 := add_le_add (add_le_add hB1 hB2) hB3'
    _ ≤ (2 + 16 * C) * q ^ 5 := by nlinarith

end Helpers

/-- **Average distance from square pyramidal numbers to the nearest square.** Let $a_n$ be the
distance from the $n$-th square pyramidal number to the nearest square, and for real $x \ge 1$
let $A(x) = \frac{1}{x} \sum_{1 \le n \le x} a_n$. There is a real constant $C$ such that for
every real $x \ge 1$,
$$\Bigl|A(x) - \frac{x^{3/2}}{5\sqrt{3}}\Bigr| \le C x^{5/4},$$
that is, $A(x) = x^{3/2} / (5\sqrt{3}) + O(x^{5/4})$ with an absolute implied constant.

Source: Anji Dong, Katerina Saettone, Kendra Song and Alexandru Zaharescu, *An Equidistribution
Result for Differences Associated with Square Pyramidal Numbers*, Journal of Integer Sequences 29
(2026), Article 26.5.5, Theorem 1 (`jis-2026-26.5.5-thm-1`); arXiv:2412.10097v2 states the error
`O(x^{17/12})`. -/
public theorem squarePyramidalSquareDistance_average_asymptotic :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) -
          x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤ C * x ^ (5 / 4 : ℝ)
    := by
  exact average_of_weighted weighted_average_bound

end

end MetaMathlibExt
