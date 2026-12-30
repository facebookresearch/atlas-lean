/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Smoothing the centered fractional part

Differences of the periodic second Bernoulli polynomial bound the centered fractional
part on both sides, even at a jump. We estimate the cosine series by finite sums and
only then take the limit.
-/

namespace MetaMathlibExt.LogarithmicDivisorMean

open Finset Real Filter
open Complex (I)

noncomputable section

private lemma low {v u : ℝ} (hv : 0 ≤ v) (hu : 0 < u) :
    (u - v) / √u ≤ 2 * √u - 2 * √v := by
  rw [div_le_iff₀ (sqrt_pos_of_pos hu)]
  nlinarith [sq_sqrt hv, sq_sqrt hu.le, sq_nonneg (√u - √v)]

private lemma high {v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    (u - v) / (u * √u) ≤ 2 / √v - 2 / √u := by
  have h := mul_nonneg (sq_nonneg (√u - √v)) (show 0 ≤ 2 * √u + √v by positivity)
  have he : (√u - √v) ^ 2 * (2 * √u + √v) =
      2 * (√u) ^ 2 * √u - 3 * (√u) ^ 2 * √v + (√v) ^ 2 * √v := by ring
  rw [he, sq_sqrt hu.le, sq_sqrt hv.le] at h
  field_simp
  linarith

private def envelope (A u : ℝ) := if u ≤ A then 2 * √u else 4 * √A - 2 * A / √u

private lemma envelope_step {A v u : ℝ} (hA : 0 < A) (hv : 0 ≤ v) (hu : 0 < u)
    (hvu : u - v = 1) :
    min 1 (A / u) / √u ≤ envelope A u - envelope A v := by
  have hs := sqrt_pos_of_pos hu
  unfold envelope
  split_ifs with h h' h'
  · exact (div_le_div_of_nonneg_right (min_le_left ..) hs.le).trans (by
      simpa only [hvu] using low hv hu)
  · linarith
  · have h₁ := low hv hA
    have h₂ := mul_le_mul_of_nonneg_left (high hA hu) hA.le
    have h₃ : A / √A = √A := (div_eq_iff (sqrt_pos_of_pos hA).ne').mpr
      (by rw [← sq, sq_sqrt hA.le])
    have h₄ : (A - v) * (A / u / √u) ≤ (A - v) / √A := by
      rw [div_eq_mul_one_div (A - v)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h')
      exact (div_le_div_of_nonneg_right ((div_le_one hu).mpr (le_of_not_ge h)) hs.le).trans
        (one_div_le_one_div_of_le (sqrt_pos_of_pos hA) (sqrt_le_sqrt (le_of_not_ge h)))
    refine (div_le_div_of_nonneg_right (min_le_right ..) hs.le).trans ?_
    calc
      _ = (u - v) * (A / u / √u) := by rw [hvu, one_mul]
      _ = (A - v) * (A / u / √u) + A * ((u - A) / (u * √u)) := by ring
      _ ≤ 2 * √A - 2 * √v + A * (2 / √A - 2 / √u) := add_le_add (h₄.trans h₁) h₂
      _ = _ := by rw [mul_sub, show A * (2 / √A) = 2 * (A / √A) by ring, h₃]; ring
  · have h₁ := mul_le_mul_of_nonneg_left (high (hA.trans (lt_of_not_ge h')) hu) hA.le
    rw [hvu] at h₁
    refine (div_le_div_of_nonneg_right (min_le_right ..) hs.le).trans ?_
    calc
      _ = A * (1 / (u * √u)) := by ring
      _ ≤ _ := h₁
      _ = _ := by ring

private lemma sum_kernel {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∑ q ∈ range N, min 1 (A / (q : ℝ)) / √q ≤ 4 * √A := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, sqrt_zero, div_zero, add_zero]
    calc
      _ ≤ ∑ q ∈ range N, (envelope A (↑(q + 1 : ℕ)) - envelope A q) := by
        exact sum_le_sum fun q _ => envelope_step hA (by positivity) (by positivity)
          (by push_cast; ring)
      _ = envelope A N - envelope A 0 := by
        simpa only [Nat.cast_zero] using sum_range_sub (fun q => envelope A q) N
      _ ≤ _ := by
        rw [show envelope A 0 = 0 by simp [envelope, hA.le], sub_zero]
        unfold envelope
        split_ifs with h
        · linarith [sqrt_le_sqrt h, sqrt_nonneg A]
        · exact sub_le_self _ (by positivity)

private lemma sum_tail (N : ℕ) :
    ∑ q ∈ range N, 1 / ((q : ℝ) * √q) ≤ 3 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, div_zero, add_zero]
    cases N with
    | zero => simp
    | succ N =>
      rw [sum_range_succ']
      let F (q : ℕ) := -(2 / √((q : ℝ) + 1))
      have h : ∑ q ∈ range N, 1 / ((↑(q + 1 + 1 : ℕ) : ℝ) * √(q + 1 + 1 : ℕ)) ≤
          ∑ q ∈ range N, (F (q + 1) - F q) := by
        refine sum_le_sum fun q _ => ?_
        have e := high (show 0 < (q : ℝ) + 1 by positivity)
          (show 0 < (q : ℝ) + 1 + 1 by positivity)
        rw [show (q : ℝ) + 1 + 1 - (q + 1) = 1 by ring] at e
        simp only [F, Nat.cast_add_one]
        linarith
      rw [sum_range_sub] at h
      have hf : F (N + 0) ≤ 0 := neg_nonpos.mpr (by positivity)
      norm_num [F] at h hf ⊢
      linarith

private def periodicB (y : ℝ) := Int.fract y ^ 2 - Int.fract y + 6⁻¹

private lemma jump (y h : ℝ) :
    periodicB (y + h) - periodicB y ≤ 2 * h * (Int.fract y - 1 / 2) + h ^ 2 := by
  let k := ⌊y + h⌋ - ⌊y⌋
  have hk : Int.fract y + h = Int.fract (y + h) + k := by
    unfold k
    push_cast
    linarith [Int.fract_add_floor y, Int.fract_add_floor (y + h)]
  have hp : 0 ≤ (k : ℝ) * (2 * Int.fract (y + h) + k - 1) := by
    rcases lt_trichotomy k 0 with hl | he | hu
    · have hl' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Int.fract_lt_one (y + h)])
    · simp [he]
    · have hu' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith [Int.fract_nonneg (y + h)])
  unfold periodicB
  nlinarith [congrArg (fun t : ℝ => t ^ 2) hk]

private def coeff (y : ℝ) (q : ℕ) := 1 / (q : ℝ) ^ 2 * cos (2 * π * q * y) / π ^ 2

private lemma fourier (y : ℝ) :
    Tendsto (fun N => ∑ q ∈ range N, coeff y q) atTop (nhds (periodicB y)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide)
    (show Int.fract y ∈ Set.Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hb : HasSum (fun q : ℕ => 1 / (q : ℝ) ^ 2 * cos (2 * π * q * Int.fract y))
      (π ^ 2 * periodicB y) := by
    convert h using 1
    change π ^ 2 * periodicB y = (-1 : ℝ) ^ 2 * (2 * π) ^ 2 / 2 /
      (Nat.factorial 2 : ℝ) * bernoulliFun 2 (Int.fract y)
    rw [bernoulliFun_two, Nat.factorial_two]
    unfold periodicB
    push_cast
    ring
  have hcos (q : ℕ) : cos (2 * π * q * Int.fract y) = cos (2 * π * q * y) := by
    rw [show 2 * π * q * Int.fract y = 2 * π * q * y - ((q : ℤ) * ⌊y⌋ : ℤ) * (2 * π) by
      rw [Int.fract]; push_cast; ring, cos_sub_int_mul_two_pi]
  simp_rw [hcos] at hb
  have hh := hb.tendsto_sum_nat.div_const (π ^ 2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 pi_pos.ne')] at hh
  simpa only [coeff, sum_div] using hh

private lemma chord (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * I) - 1‖ ≤ |u| ∧ ‖Complex.exp ((u : ℂ) * I) - 1‖ ≤ 2 := by
  constructor
  · rw [mul_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · exact (norm_sub_le ..).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)

private lemma cos_diff (S : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) (w : ℝ) :
    |∑ i ∈ S, (cos (2 * π * q * (f i + w)) - cos (2 * π * q * f i))| ≤
      ‖Complex.exp (((2 * π * q * w : ℝ) : ℂ) * I) - 1‖ *
      ‖∑ i ∈ S, Complex.exp (2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ))‖ := by
  rw [← norm_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [mul_sum, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sub_mul, one_mul, ← Complex.exp_add, Complex.sub_re]
  have h₁ : ((2 * π * q * w : ℝ) : ℂ) * I + 2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ) =
      ((2 * π * q * (f i + w) : ℝ) : ℂ) * I := by push_cast; ring
  have h₂ : 2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ) =
      ((2 * π * q * f i : ℝ) : ℂ) * I := by push_cast; ring
  rw [h₁, h₂, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]

private lemma weighted_chord {u h b c D : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : D ≤ 2 * π * u * h) (hD' : D ≤ 2) :
    1 / u ^ 2 * (D * (b * √u + c / √u)) / π ^ 2 ≤
      2 * h / π * (b * (min 1 (1 / (π * h) / u) / √u) + c * (1 / (u * √u))) := by
  let m := min 1 (1 / (π * h) / u)
  have hm : D ≤ 2 * π * u * h * m := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_min ((div_le_one (by positivity)).mpr hD) (by field_simp; linarith)
  have hs := sqrt_pos_of_pos hu
  calc
    _ ≤ 1 / u ^ 2 * (2 * π * u * h * m * (b * √u + c / √u)) / π ^ 2 := by gcongr
    _ = 2 * h / π * (b * (m / √u) + c * (m / (u * √u))) := by
      field_simp
      rw [sq_sqrt hu.le]
      ring
    _ ≤ _ := by
      have : m ≤ 1 := min_le_left ..
      gcongr

private lemma coeff_bound (S : Finset ℕ) (f : ℕ → ℝ) {h w b c : ℝ} (hh : 0 < h)
    (hw : |w| = h) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ q : ℕ, 1 ≤ q →
      ‖∑ i ∈ S, Complex.exp (2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ))‖ ≤ b * √q + c / √q)
    (q : ℕ) :
    |∑ i ∈ S, (coeff (f i + w) q - coeff (f i) q)| ≤
      2 * h / π * (b * (min 1 (1 / (π * h) / q) / √q) + c * (1 / (q * √q))) := by
  by_cases hq : q = 0
  · simp [hq, coeff]
  have hq' : 1 ≤ q := Nat.pos_of_ne_zero hq
  have qp : (0 : ℝ) < q := by exact_mod_cast hq'
  obtain ⟨hd, hd'⟩ := chord (2 * π * q * w)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * (q : ℝ)), hw] at hd
  simp only [coeff, ← sub_div, ← mul_sub, ← sum_div, ← mul_sum, abs_div, abs_mul,
    abs_of_pos (show 0 < 1 / (q : ℝ) ^ 2 by positivity), abs_of_pos (sq_pos_of_pos pi_pos)]
  refine le_trans ?_ (weighted_chord qp hh hb hc hd hd')
  have h₁ := (cos_diff S f q w).trans
    (mul_le_mul_of_nonneg_left (he q hq') (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)

private lemma diff_bound (S : Finset ℕ) (f : ℕ → ℝ) {h w b c : ℝ} (hh : 0 < h)
    (hw : |w| = h) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ q : ℕ, 1 ≤ q →
      ‖∑ i ∈ S, Complex.exp (2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ))‖ ≤ b * √q + c / √q) :
    |∑ i ∈ S, (periodicB (f i + w) - periodicB (f i))| ≤
      2 * h * ((4 * b * √(1 / (π * h)) + 3 * c) / π) := by
  have ht (i : ℕ) : Tendsto (fun N => ∑ q ∈ range N, (coeff (f i + w) q - coeff (f i) q))
      atTop (nhds (periodicB (f i + w) - periodicB (f i))) := by
    simp_rw [sum_sub_distrib]
    exact (fourier _).sub (fourier _)
  refine le_of_tendsto (tendsto_finsetSum S (fun i _ => ht i)).abs (Eventually.of_forall ?_)
  intro N
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun q _ => coeff_bound S f hh hw hb hc he q).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  calc
    _ ≤ 2 * h / π * (b * (4 * √(1 / (π * h))) + c * 3) := by
      have h₁ := sum_kernel (by positivity : 0 < 1 / (π * h)) N
      have h₂ := sum_tail N
      gcongr
    _ = _ := by ring

/-- Suppose `b, c ≥ 0` and the sum of `exp(2πi q f(i))` over a finite set `S` has norm at
most `b √q + c / √q` for every positive integer `q`. For any `h > 0`, the absolute value of
the sum of `fract (f i) - 1/2` over `S` is at most `h |S| / 2 + (4b √(1 / (πh)) + 3c) / π`. -/
public theorem abs_sum_fract_sub_half (S : Finset ℕ) (f : ℕ → ℝ) {h b c : ℝ}
    (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : ∀ q : ℕ, 1 ≤ q →
      ‖∑ i ∈ S, Complex.exp (2 * (π : ℂ) * I * ((q * f i : ℝ) : ℂ))‖ ≤ b * √q + c / √q) :
    |∑ i ∈ S, (Int.fract (f i) - 1 / 2)| ≤
      h * S.card / 2 + (4 * b * √(1 / (π * h)) + 3 * c) / π := by
  have lower (w : ℝ) (hw : |w| = h) :
      -(2 * h * ((4 * b * √(1 / (π * h)) + 3 * c) / π)) ≤
        2 * w * (∑ i ∈ S, (Int.fract (f i) - 1 / 2)) + S.card * w ^ 2 := by
    refine (abs_le.mp (diff_bound S f hh hw hb hc he)).1.trans ?_
    simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S) (fun i _ => jump (f i) w)
  have h₂ : 0 < 2 * h := by positivity
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ h₂).mp
    linarith only [lower h (abs_of_pos hh)]
  · apply (mul_le_mul_iff_right₀ h₂).mp
    linarith only [lower (-h) (by rw [abs_neg, abs_of_pos hh])]

end

end MetaMathlibExt.LogarithmicDivisorMean
