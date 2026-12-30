/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.PerrinZeroUnique
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Certificate
import MathlibExt.NumberTheory.PerrinNegSquares

/-!
# Bounds for negative-index Perrin numbers

In the backward Binet formula the two large terms can nearly cancel. We bound the height
of the quotient of the two nonreal roots, then apply Matveev's two-logarithm bound to
control this cancellation.
-/

namespace MetaMathlibExt

open NumberField PerrinNegSq

section Height

variable {K : Type*} [Field K] [NumberField K]

private lemma finitePlace_eq_one (v : FinitePlace K) {x : K} (hx : x ^ 3 = x + 1) :
    v x = 1 := by
  have h := v.add_le x 1
  rw [← hx, map_pow, map_one] at h
  have hu : v x ≤ 1 := by
    by_contra! hlt
    rw [max_eq_left hlt.le] at h
    exact (lt_self_pow₀ hlt (by decide : 1 < 3)).not_ge h
  have hl := v.add_le (x ^ 3) (-x)
  rw [show x ^ 3 + -x = 1 by rw [hx, add_right_comm, add_neg_cancel, zero_add],
    map_one, map_pow, map_neg_eq_map] at hl
  exact le_antisymm hu (hl.trans (max_le
    (pow_le_of_le_one (apply_nonneg _ _) hu (by decide)) le_rfl))

private lemma root_norm_bounds {z : ℂ} (hz : z ^ 3 = z + 1) :
    2 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 / 3 := by
  have hlo := norm_sub_le (z ^ 3) z
  rw [show z ^ 3 - z = 1 by rw [hz, add_sub_cancel_left], norm_one, norm_pow] at hlo
  have hhi := norm_add_le z 1
  rw [← hz, norm_pow, norm_one] at hhi
  constructor
  · by_contra! h
    linarith [pow_le_pow_left₀ (norm_nonneg z) h.le 3]
  · by_contra! h
    have hp : 0 < ‖z‖ ^ 2 + 4 / 3 * ‖z‖ + 7 / 9 := by positivity
    nlinarith [mul_pos (sub_pos.mpr h) hp]

private lemma log_ratio_le (v : InfinitePlace K) {x y : K}
    (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) :
    Real.log (v (x / y)) ≤ Real.log 2 := by
  have bounds (z : K) (hz : z ^ 3 = z + 1) : 2 / 3 ≤ v z ∧ v z ≤ 4 / 3 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact root_norm_bounds (by rw [← map_pow, hz, map_add, map_one])
  obtain ⟨hx₀, hx₁⟩ := bounds x hx
  have hy₀ := (bounds y hy).1
  rw [map_div₀]
  exact Real.log_le_log (div_pos (by linarith) (by linarith))
    ((div_le_iff₀ (by linarith : 0 < v y)).mpr (by linarith))

-- Pair each infinite-place contribution with the one for the inverse quotient.
private lemma ratio_height_le {x y : K} (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1)
    (hd : Module.finrank ℚ K ≤ 6) :
    (Module.finrank ℚ K : ℝ) * absLogHeight₁ (x / y) ≤ 2.25 := by
  have hfin {a b : K} (ha : a ^ 3 = a + 1) (hb : b ^ 3 = b + 1) :
      ∑ᶠ v : FinitePlace K, Real.posLog (v (a / b)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    simp [map_div₀, finitePlace_eq_one v ha, finitePlace_eq_one v hb]
  have hsum : Height.logHeight₁ (x / y) + Height.logHeight₁ (y / x) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, hfin hx hy, hfin hy hx,
      add_zero, add_zero, ← Finset.sum_add_distrib, ← InfinitePlace.sum_mult_eq]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, ← inv_div x y, map_inv₀, ← Real.abs_log_eq_posLog_add_posLog_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine abs_le.mpr ⟨?_, log_ratio_le v hx hy⟩
    rw [neg_le, ← Real.log_inv, ← map_inv₀, inv_div]
    exact log_ratio_le v hy hx
  rw [← inv_div x y, Height.logHeight₁_inv] at hsum
  rw [MatveevTwoLogsComplex.Internal.normalized]
  have hd' : (Module.finrank ℚ K : ℝ) ≤ 6 := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_right hd' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
    Real.log_two_lt_d9]

end Height

section Separation

private lemma sa_sq_eq : sa ^ 2 = ra := by
  simpa using sa_pow_even 1

private lemma log_xi_le : ‖Complex.log xi‖ ≤ 2.25 := by
  have hnorm : ‖xi + 1‖ = ra * sa := by
    rw [xi_def, div_add_one rb_ne_zero, norm_div, norm_rb, div_inv_eq_mul,
      show rc + rb = -(ra : ℂ) by linear_combination sum_roots,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ra_pos]
  have hsq : ‖xi + 1‖ ^ 2 = ra + 1 := by
    rw [hnorm, mul_pow, sa_sq_eq, ← pow_succ, ra_cube]
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    norm_xi, Complex.normSq_one, map_one, mul_one] at hsq
  have hre : 0 ≤ xi.re := by linarith [one_lt_ra]
  rw [Complex.log, norm_xi, Real.log_one, Complex.ofReal_zero, zero_add, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  linarith [Complex.abs_arg_le_pi_div_two_iff.mpr hre, Real.pi_lt_d2]

private lemma one_le_abs_perrinNeg (k : ℕ) : 1 ≤ |(perrinNeg k : ℝ)| := by
  exact_mod_cast Int.one_le_abs (perrin_zero_unique.2 k)

-- Exact cancellation would leave a nonzero integer of absolute value less than one.
private lemma xi_pow_add_one_ne_zero {k : ℕ} (hk : 0 < k) : xi ^ k + 1 ≠ 0 := by
  intro h
  have he := perrinNeg_sub k
  rw [h, mul_zero, sub_eq_zero] at he
  have he' : (perrinNeg k : ℝ) = ra⁻¹ ^ k := by exact_mod_cast he
  have hlo := one_le_abs_perrinNeg k
  rw [he', abs_of_pos (pow_pos (inv_pos.mpr ra_pos) _)] at hlo
  exact (pow_lt_one₀ (inv_pos.mpr ra_pos).le (inv_lt_one_of_one_lt₀ one_lt_ra) hk.ne').not_ge hlo

private lemma matveev_exponent_le {D k : ℕ} (hD : 1 ≤ D) (hd : D ≤ 6)
    (hk : 6 ≤ k) (hlog : 20 ≤ Real.log k) :
    9.20483 * 10 ^ 11 * (D : ℝ) ^ 2 * 2.25 * 3.15 * (1 + Real.log D) *
      (1 + Real.log (2 * (k : ℝ))) ≤ 8 * 10 ^ 14 * Real.log k := by
  have hD₀ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD₁ : (D : ℝ) ≤ 6 := by exact_mod_cast hd
  have hlogD : Real.log D ≤ 2 := by
    apply (Real.log_le_log (by positivity) hD₁).trans
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlogk : 1 + Real.log (2 * (k : ℝ)) ≤ 1.1 * Real.log k := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hD' := Real.log_nonneg hD₀
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂k : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 9.20483 * 10 ^ 11 * (6 : ℝ) ^ 2 * 2.25 * 3.15 * (1 + 2) *
        (1.1 * Real.log k) := by gcongr
    _ ≤ _ := by linarith

private lemma xi_separation {k : ℕ} (hk : 6 ≤ k) (hlog : 20 ≤ Real.log k) :
    Real.exp (-(8 * 10 ^ 14 * Real.log k)) < ‖xi ^ k + 1‖ := by
  let : NumberField K1 := {}
  let f : K1 →+* ℂ := K1.val.toRingHom
  let x : K1 := ⟨rc, rc_mem_K1⟩
  let y : K1 := ⟨rb, rb_mem_K1⟩
  have hx : x ^ 3 = x + 1 := by
    apply Subtype.ext
    change rc ^ 3 = rc + 1
    linear_combination rc ^ 2 * sum_roots - rc * pair_roots + prod_roots
  have hy : y ^ 3 = y + 1 := by
    apply Subtype.ext
    change rb ^ 3 = rb + 1
    linear_combination rb ^ 2 * sum_roots - rb * pair_roots + prod_roots
  have hx₀ : x ≠ 0 := fun h => rc_ne_zero (congrArg Subtype.val h)
  have hy₀ : y ≠ 0 := fun h => rb_ne_zero (congrArg Subtype.val h)
  have hf : f (x / y) = xi := by rw [map_div₀, xi_def]; rfl
  -- Use the ratio and -1 with exponents k and 1, respectively.
  have h₁ : max (max ((Module.finrank ℚ K1 : ℝ) * absLogHeight₁ (x / y))
      ‖Complex.log (f (x / y))‖) 0.16 ≤ 2.25 := by
    rw [hf]
    exact max_le (max_le (ratio_height_le hx hy finrank_K1) log_xi_le) (by norm_num)
  have h₂ : max (max ((Module.finrank ℚ K1 : ℝ) * absLogHeight₁ (-1 : K1))
      ‖Complex.log (f (-1))‖) 0.16 ≤ 3.15 := by
    rw [MatveevTwoLogsComplex.Internal.normalized, Height.logHeight₁_neg, Height.logHeight₁_one,
      map_neg, map_one, Complex.log_neg_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact max_le (max_le (by norm_num) Real.pi_lt_d2.le) (by norm_num)
  have hΛ : f (x / y) ^ (k : ℤ) * f (-1) ^ (1 : ℤ) - 1 = -(xi ^ k + 1) := by
    rw [hf, map_neg, map_one, zpow_natCast, zpow_one]
    ring
  have hne : f (x / y) ^ (k : ℤ) * f (-1) ^ (1 : ℤ) - 1 ≠ 0 := by
    rw [hΛ, neg_ne_zero]
    exact xi_pow_add_one_ne_zero (by omega)
  have h := matveev_two_logs_complex_lower_bound (B := k) f (div_ne_zero hx₀ hy₀)
    (neg_ne_zero.mpr one_ne_zero) (k : ℤ) 1 (by simp)
    (by norm_num; exact_mod_cast (show 1 ≤ k by omega)) h₁ h₂ hne
  rw [hΛ, norm_neg] at h
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg
    (matveev_exponent_le Module.finrank_pos finrank_K1 hk hlog))) h

end Separation

-- A nonnegative target exponent already puts k in the range of the separation estimate.
private lemma log_ge_twenty {k : ℕ} (hk : 6 ≤ k)
    (h : 0 ≤ (k : ℝ) / 2 - 3 * 10 ^ 15 * Real.log k) : 20 ≤ Real.log k := by
  have hlo : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.exp_one_lt_d9]
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hhi : Real.exp 20 ≤ 3 ^ 20 := by
    rw [show (20 : ℝ) = ↑(20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  linarith

private lemma perrin_lower {k : ℕ} (hk : 6 ≤ k) :
    ra ^ ((k : ℝ) / 2 - 3 * 10 ^ 15 * Real.log k) < |(perrinNeg k : ℝ)| := by
  let t := (k : ℝ) / 2 - 3 * 10 ^ 15 * Real.log k
  change ra ^ t < _
  rcases lt_or_ge t 0 with ht | ht
  · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_ra ht).trans_le (one_le_abs_perrinNeg k)
  have hlog := log_ge_twenty hk ht
  have ht₁ := Real.one_le_rpow one_lt_ra.le ht
  -- The factor of two absorbs the subtracted one in the reverse Binet inequality.
  have hmargin : 2 * ra ^ t ≤ sa ^ k * Real.exp (-(8 * 10 ^ 14 * Real.log k)) := by
    have hs := pow_pos sa_pos k
    have hr := Real.rpow_pos_of_pos ra_pos t
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) hr.ne', Real.log_rpow ra_pos,
      Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      ← sa_sq_eq, Real.log_pow]
    push_cast
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_right log_sa_ge' (by linarith : 0 ≤ Real.log k),
      Real.log_two_lt_d9]
  have hlt := hmargin.trans_lt (mul_lt_mul_of_pos_left (xi_separation hk hlog) (pow_pos sa_pos k))
  linarith [abs_perrinNeg_ge' k]

private lemma perrin_upper {k : ℕ} (hk : 6 ≤ k) : |(perrinNeg k : ℝ)| < 2.01 * sa ^ k := by
  have hs : 1.1509 < sa := by nlinarith [sa_sq_eq, sa_pos, ra_gt]
  by_cases h : 34 ≤ k
  · have hpow : 100 < sa ^ k := calc
      (100 : ℝ) < 1.1509 ^ 34 := by norm_num
      _ ≤ sa ^ 34 := pow_le_pow_left₀ (by norm_num) hs.le _
      _ ≤ sa ^ k := pow_le_pow_right₀ one_lt_sa.le h
    linarith [abs_perrinNeg_le' k]
  · refine lt_of_lt_of_le ?_ (show 2.01 * (1.1509 : ℝ) ^ k ≤ 2.01 * sa ^ k by gcongr)
    interval_cases k <;> norm_num [perrinNeg]

private lemma eq_ra_of_cube {α : ℝ} (hα : α ^ 3 = α + 1) : α = ra := by
  have hpos : 0 < α ^ 2 + α * ra + ra ^ 2 - 1 := by
    nlinarith [sq_nonneg (2 * α + ra), ra_gt]
  have he : (α - ra) * (α ^ 2 + α * ra + ra ^ 2 - 1) = 0 := by
    linear_combination hα - ra_cube
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')

/-- **Size of the Perrin numbers at negative indices.** Let $\alpha$ be a real number with
$\alpha^3 = \alpha + 1$ (the real root of $X^3 - X - 1$), and let $R_{-k}$ denote the Perrin
sequence extended to negative indices. For every integer $k \ge 6$,

$$\alpha^{k/2 - 3 \cdot 10^{15} \log k} < |R_{-k}| < 2.01 \, \alpha^{k/2}.$$

The source quotes this bound from Bravo, Bravo and Luca.

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Lemma 1
(`integers-2025-A70-lem-1`). -/
public theorem perrinNeg_abs_bounds {α : ℝ} (hα : α ^ 3 = α + 1) {k : ℕ} (hk : 6 ≤ k) :
    α ^ ((k : ℝ) / 2 - 3 * 10 ^ 15 * Real.log k) < |(perrinNeg k : ℝ)| ∧
      |(perrinNeg k : ℝ)| < 2.01 * α ^ ((k : ℝ) / 2) := by
  rw [eq_ra_of_cube hα]
  refine ⟨perrin_lower hk, ?_⟩
  rw [show (k : ℝ) / 2 = 1 / 2 * k by ring, Real.rpow_mul_natCast ra_pos.le, ← Real.sqrt_eq_rpow,
    (Real.sqrt_eq_iff_eq_sq ra_pos.le sa_pos.le).mpr sa_sq_eq.symm]
  exact perrin_upper hk

end MetaMathlibExt
