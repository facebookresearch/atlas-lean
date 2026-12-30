/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Cosine coefficients of a translated absolute cosine

If the mean of `|cos t - k|` over `[0, 2π]` is `1 - k`, then `0.32 ≤ k ≤ 0.34`.
Throughout this range, integration by parts on either side of `arccos k` bounds the
first two cosine coefficients. An energy estimate applies to every finite set of
positive frequencies.
-/

open Real intervalIntegral Finset
open MeasureTheory (volume)

namespace MetaMathlibExt.AbsoluteCosine

private theorem split (k : ℝ) (hk : -1 ≤ k) (hk' : k ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..π, |cos t - k| * g t) =
      (∫ t in (0 : ℝ)..arccos k, (cos t - k) * g t) -
      ∫ t in arccos k..π, (cos t - k) * g t := by
  have hf : Continuous (fun t => |cos t - k| * g t) := by fun_prop
  rw [← integral_add_adjacent_intervals (b := arccos k) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), sub_eq_add_neg, ← integral_neg]
  congr 1
  · apply integral_congr
    rw [Set.uIcc_of_le (arccos_nonneg k)]
    intro t ht
    have h := cos_le_cos_of_nonneg_of_le_pi ht.1 (arccos_le_pi k) ht.2
    rw [cos_arccos hk hk'] at h
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · apply integral_congr
    rw [Set.uIcc_of_le (arccos_le_pi k)]
    intro t ht
    have h := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg k) ht.2 ht.1
    rw [cos_arccos hk hk'] at h
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_mul]

private noncomputable def area (k : ℝ) := ∫ t in (0 : ℝ)..π, |cos t - k|

private theorem area_eq (k : ℝ) (hk : -1 ≤ k) (hk' : k ≤ 1) :
    area k = 2 * (sin (arccos k) - k * arccos k) + π * k := by
  have h := split k hk hk' (g := fun _ => 1) continuous_const
  simp only [mul_one, integral_sub (continuous_cos.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_const, smul_eq_mul, integral_cos,
    sin_zero, sin_pi] at h
  unfold area
  linarith

private theorem area_mono {k l : ℝ} (h : k ≤ l) : area k + π * k ≤ area l + π * l := by
  have hi (k : ℝ) : IntervalIntegrable (fun t => |cos t - k|) volume 0 π :=
    (continuous_cos.sub continuous_const).abs.intervalIntegrable _ _
  have hc (k : ℝ) : IntervalIntegrable (fun _ => k) volume 0 π :=
    continuous_const.intervalIntegrable _ _
  have hm := integral_mono_on pi_pos.le ((hi k).add (hc k)) ((hi l).add (hc l)) (fun t _ => by
    have := abs_sub_le (cos t) l k
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    linarith)
  simp only [integral_add (hi _) (hc _), integral_const, sub_zero, smul_eq_mul] at hm
  exact hm

private theorem corner {k : ℝ} (hk : 0.32 ≤ k) (hk' : k ≤ 0.34) :
    1.22 ≤ arccos k ∧ arccos k ≤ 1.25 ∧ 0.94 ≤ sin (arccos k) ∧ sin (arccos k) ≤ 0.95 := by
  have hcos : cos (arccos k) = k := cos_arccos (by linarith) (by linarith)
  have ht := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg k) (arccos_le_pi k)
  have he := sin_sq_add_cos_sq (arccos k)
  rw [hcos] at he
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · by_contra! h
    have ha : 0.3507 ≤ π / 2 - 1.22 := by linarith [pi_gt_d4]
    have hb : π / 2 - 1.22 ≤ 0.351 := by linarith [pi_lt_d4]
    have hc := sin_bound (x := π / 2 - 1.22) (by rw [abs_le]; constructor <;> linarith)
    rw [sin_pi_div_two_sub, abs_of_pos (by linarith : 0 < π / 2 - 1.22), abs_le] at hc
    have hd := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg k) (by linarith [pi_gt_d4]) h.le
    linarith [show (π / 2 - 1.22) ^ 3 ≤ 0.351 ^ 3 by gcongr,
      show (π / 2 - 1.22) ^ 5 ≤ 0.351 ^ 5 by gcongr]
  · by_contra! h
    have ha : 0.3207 ≤ π / 2 - 1.25 := by linarith [pi_gt_d4]
    have hb : π / 2 - 1.25 ≤ 0.321 := by linarith [pi_lt_d4]
    have hc := sin_bound (x := π / 2 - 1.25) (by rw [abs_le]; constructor <;> linarith)
    rw [sin_pi_div_two_sub, abs_of_pos (by linarith : 0 < π / 2 - 1.25), abs_le] at hc
    have hd := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (arccos_le_pi k) h.le
    linarith [show (0.3207 : ℝ) ^ 3 ≤ (π / 2 - 1.25) ^ 3 by gcongr,
      show (π / 2 - 1.25) ^ 5 ≤ 0.321 ^ 5 by gcongr]

private theorem half_mean {k : ℝ}
    (h : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k) :
    area k = π * (1 - k) := by
  have hc : Continuous (fun t => |cos t - k|) := by fun_prop
  have hr := integral_comp_sub_left (a := 0) (b := π) (fun x => |cos x - k|) (2 * π)
  simp only [cos_two_pi_sub, show 2 * π - π = π by ring, sub_zero] at hr
  rw [← integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← hr, inv_mul_eq_div, div_eq_iff (by positivity)] at h
  unfold area
  linarith

/-- If the mean of `|cos t - k|` over `[0, 2π]` is `1 - k`, then `0.32 ≤ k ≤ 0.34`. -/
public theorem shift_bounds {k : ℝ}
    (h : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k) :
    0.32 ≤ k ∧ k ≤ 0.34 := by
  have he := half_mean h
  constructor
  · by_contra! hk
    have hm := area_mono hk.le
    rw [area_eq 0.32 (by norm_num) (by norm_num)] at hm
    linarith [corner (k := 0.32) le_rfl (by norm_num), pi_gt_d4]
  · by_contra! hk
    have hm := area_mono hk.le
    rw [area_eq 0.34 (by norm_num) (by norm_num)] at hm
    linarith [corner (k := 0.34) (by norm_num) le_rfl, pi_lt_d4]

private noncomputable def coeff (k : ℝ) (n : ℕ) :=
  2 / π * ∫ t in (0 : ℝ)..π, |cos t - k| * cos (n * t)

private theorem parts (k : ℝ) (n : ℕ) (a b : ℝ) :
    (n : ℝ) * (∫ t in a..b, (cos t - k) * cos (n * t)) =
      (cos b - k) * sin (n * b) - (cos a - k) * sin (n * a) +
        ∫ t in a..b, sin t * sin (n * t) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => sin (n * t)) (n * cos (n * x)) x := by
    simpa [mul_comm] using (((hasDerivAt_id' x).const_mul (n : ℝ)).sin)
  have hi := integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u' := fun t => -sin t) (v' := fun t => n * cos (n * t))
    (fun t _ => (hasDerivAt_cos t).sub_const k) (fun t _ => hd t)
    (continuous_sin.neg.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [neg_mul, integral_neg, sub_neg_eq_add, mul_left_comm (cos _ - k) (n : ℝ),
    integral_const_mul] at hi
  exact hi

private theorem coeff_identity {k : ℝ} (hk : -1 ≤ k) (hk' : k ≤ 1) (n : ℕ) :
    (π / 2) * (n * coeff k n) =
      (∫ t in (0 : ℝ)..arccos k, sin t * sin (n * t)) -
        ∫ t in arccos k..π, sin t * sin (n * t) := by
  rw [coeff, split k hk hk' (by fun_prop), ← mul_assoc (n : ℝ), mul_comm (n : ℝ),
    mul_assoc (2 / π), mul_sub (n : ℝ), parts, parts, cos_arccos hk hk', sin_nat_mul_pi]
  simp only [sub_self, zero_mul, mul_zero, sin_zero, zero_add]
  field_simp

private theorem first_coefficients {k : ℝ} (hk : 0.32 ≤ k) (hk' : k ≤ 0.34) :
    0.39 ≤ -coeff k 1 ∧ -coeff k 1 ≤ 0.43 ∧ 0.35 ≤ coeff k 2 ∧ coeff k 2 ≤ 0.37 := by
  obtain ⟨ha, hb, hs, ht⟩ := corner hk hk'
  have hc := coeff_identity (k := k) (by linarith) (by linarith)
  have h1 := hc 1
  have h2 := hc 2
  simp only [Nat.cast_one, one_mul, ← sq, integral_sin_sq, sin_zero, sin_pi,
    cos_arccos (show -1 ≤ k by linarith) (show k ≤ 1 by linarith)] at h1
  have hprod (t : ℝ) : sin t * sin (2 * t) = 2 * (sin t ^ 2 * cos t) := by
    rw [sin_two_mul]; ring
  simp only [Nat.cast_ofNat, hprod, integral_const_mul, integral_sin_sq_mul_cos,
    sin_zero, sin_pi] at h2
  have hu := mul_le_mul hk hs (by norm_num) (by linarith)
  have hv := mul_le_mul hk' ht (by linarith) (by norm_num)
  have hx : (0.94 : ℝ) ^ 3 ≤ sin (arccos k) ^ 3 := by gcongr
  have hy : sin (arccos k) ^ 3 ≤ 0.95 ^ 3 := by gcongr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply le_of_mul_le_mul_left _ pi_pos <;>
    linarith [pi_gt_d4, pi_lt_d4]

private theorem orthogonal (i j : ℕ) :
    (∫ t in (0 : ℝ)..π, sin (↑(i + 1) * t) * sin (↑(j + 1) * t)) =
      if i = j then π / 2 else 0 := by
  have hint (m : ℤ) : (∫ t in (0 : ℝ)..π, cos (m * t)) = if m = 0 then π else 0 := by
    by_cases hm : m = 0
    · simp [hm]
    rw [integral_comp_mul_left cos (by exact_mod_cast hm : (m : ℝ) ≠ 0), integral_cos,
      sin_int_mul_pi, mul_zero, sin_zero, ite_eq_right hm, sub_self, smul_zero]
  have h (t : ℝ) : sin (↑(i + 1) * t) * sin (↑(j + 1) * t) = (1 / 2 : ℝ) *
      (cos (((↑i + 1 - (↑j + 1) : ℤ) : ℝ) * t) - cos (((↑i + 1 + (↑j + 1) : ℤ) : ℝ) * t)) := by
    push_cast
    rw [sub_mul, add_mul (↑i + 1 : ℝ) (↑j + 1), cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hint, hint,
    ite_eq_right (show (i : ℤ) + 1 + (j + 1) ≠ 0 by omega)]
  split_ifs <;> first | omega | ring

private theorem analysis_sum (s : Finset ℕ) (a : ℕ → ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (u v : ℝ) :
    (∫ t in u..v, g t * ∑ j ∈ s, a j * sin (↑(j + 1) * t)) =
      ∑ j ∈ s, a j * ∫ t in u..v, g t * sin (↑(j + 1) * t) := by
  simp_rw [mul_sum, mul_left_comm (g _) (a _)]
  rw [integral_finsetSum (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [integral_const_mul]

private theorem energy {k : ℝ} (hk : -1 ≤ k) (hk' : k ≤ 1) (s : Finset ℕ) :
    ∑ j ∈ s, (↑(j + 1) * coeff k (j + 1)) ^ 2 ≤ 1 := by
  let a (j : ℕ) := (↑(j + 1) : ℝ) * coeff k (j + 1)
  let P (t : ℝ) := ∑ j ∈ s, a j * sin (↑(j + 1) * t)
  have hp : Continuous P := by unfold P; fun_prop
  have hsq : (∫ t in (0 : ℝ)..π, P t ^ 2) = π / 2 * ∑ j ∈ s, a j ^ 2 := by
    simp_rw [sq]
    rw [analysis_sum s a hp, mul_sum]
    apply sum_congr rfl
    intro j hj
    simp_rw [mul_comm (P _) (sin _)]
    rw [analysis_sum s a (g := fun t => sin (↑(j + 1) * t)) (by fun_prop)]
    simp_rw [orthogonal, mul_ite, mul_zero, sum_ite_eq_of_mem _ _ _ hj]
    ring
  have hcross : (∫ t in (0 : ℝ)..arccos k, sin t * P t) -
      (∫ t in arccos k..π, sin t * P t) = π / 2 * ∑ j ∈ s, a j ^ 2 := by
    rw [analysis_sum s a continuous_sin, analysis_sum s a continuous_sin, ← sum_sub_distrib,
      mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub, ← coeff_identity hk hk']
    unfold a
    ring
  have hsum (u v : ℝ) (hu : u ≤ v) (r : ℝ) (hr : r ^ 2 = 1) :
      2 * r * (∫ t in u..v, sin t * P t) ≤ ∫ t in u..v, sin t ^ 2 + P t ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_on hu (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    nlinarith [sq_nonneg (r * sin t - P t), congrArg (· * sin t ^ 2) hr]
  have hi : Continuous (fun t => sin t ^ 2 + P t ^ 2) := by fun_prop
  have hh := add_le_add (hsum 0 _ (arccos_nonneg k) 1 (by norm_num))
    (hsum _ _ (arccos_le_pi k) (-1) (by norm_num))
  rw [integral_add_adjacent_intervals (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_sq, sin_zero, sin_pi, hsq] at hh
  change ∑ j ∈ s, a j ^ 2 ≤ 1
  apply le_of_mul_le_mul_left _ pi_pos
  linarith

/-- For `0.32 ≤ k ≤ 0.34`, the first two nonconstant cosine coefficients of `|cos t - k|`
have opposite signs. The sum of the squared coefficients weighted by frequency squared
is at most one on every finite set of positive frequencies, indexed by `j + 1`. -/
public theorem coefficient_bounds {k : ℝ} (hk : 0.32 ≤ k) (hk' : k ≤ 0.34) :
    let c (n : ℕ) := 2 / π * ∫ t in (0 : ℝ)..π, |cos t - k| * cos (n * t)
    (0.39 ≤ -c 1 ∧ -c 1 ≤ 0.43 ∧ 0.35 ≤ c 2 ∧ c 2 ≤ 0.37) ∧
      ∀ s : Finset ℕ, ∑ j ∈ s, (↑(j + 1) * c (j + 1)) ^ 2 ≤ 1 :=
  ⟨first_coefficients hk hk', energy (by linarith) (by linarith)⟩

end MetaMathlibExt.AbsoluteCosine
