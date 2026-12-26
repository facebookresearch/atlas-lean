/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.RingGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
# The power map on each disk

The inverse branches of the power map partition the annulus into sheets. Each branch
has one distinguished root on the ray bounding it from the left.
-/

noncomputable section
namespace AlternatingValence

open Complex Set
open scoped Real

/-- Power of the normalized coordinate on the `j`th disk. -/
@[expose] public def power (j m : ℕ) (z : ℂ) := coord j z ^ m

/-- The `k`th grid site on the `j`th disk for multiplicity `m`. -/
@[expose] public def site (j m k : ℕ) := center j + arm j * exp (angle m k * I)

/-- The squared radius threshold in coordinates scaled by the modulus of center `j`. -/
@[expose] public def threshold (j : ℕ) (r : ℝ) := (r / radius j) ^ 2

private def phase (w : ℂ) : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * π

/-- The angular sector in the `j`th coordinate, with the center omitted and argument
in `[0, 2π)` restricted to `[angle m k, angle m (k+1))`. -/
public def sheet (j m k : ℕ) : Set ℂ :=
  {z | coord j z ≠ 0 ∧ phase (coord j z) ∈ Ico (angle m k) (angle m (k + 1))}

variable {j m k : ℕ} {z w : ℂ} {r x y : ℝ}

/-- By `HasDerivAt.div_const`, the affine coordinate has derivative `(arm j)⁻¹`. -/
public lemma coord_deriv (j : ℕ) (z : ℂ) : HasDerivAt (coord j) (arm j)⁻¹ z := by
  unfold coord
  simpa only [one_div] using ((hasDerivAt_id' z).sub_const (center j)).div_const (arm j)

/-- The normalized power is entire, by `AnalyticAt.pow` applied to the affine coordinate. -/
public lemma power_analytic (j m : ℕ) (z : ℂ) : AnalyticAt ℂ (power j m) z := by
  exact (show AnalyticAt ℂ (coord j) z by unfold coord; fun_prop).pow m

/-- The derivative of the normalized power, by `HasDerivAt.pow` applied to `coord_deriv`. -/
public lemma power_deriv (j m : ℕ) (z : ℂ) :
    HasDerivAt (power j m) (m * coord j z ^ (m - 1) * (arm j)⁻¹) z := by
  exact (coord_deriv j z).pow m

/-- At a grid site, the affine coordinate is the corresponding unit vector. -/
@[simp] public lemma coord_site (j m k : ℕ) :
    coord j (site j m k) = exp (angle m k * I) := by
  simp [coord, site, arm_ne]

/-- Grid sites lie in the enlarged disk. -/
public lemma near_site (j m k : ℕ) : near j (site j m k) := by
  unfold near
  rw [coord_site, norm_exp_ofReal_mul_I]
  norm_num

/-- At every grid site the normalized power is one, for positive multiplicity. -/
public lemma power_site (j k : ℕ) (hm : 0 < m) : power j m (site j m k) = 1 := by
  rw [power, coord_site, ← exp_nat_mul, ← exp_nat_mul_two_pi_mul_I k]
  congr 1
  unfold angle
  push_cast
  field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne']

private lemma angle_range (hk : k < m) : angle m k ∈ Ico 0 (2 * π) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold angle
  refine ⟨by positivity, ?_⟩
  calc
    _ < (m : ℝ) * (2 * π / m) := by gcongr
    _ = _ := by field_simp

private lemma angle_inj (hd : |x - y| < 2 * π) (he : exp (x * I) = exp (y * I)) : x = y := by
  apply eq_of_circleMap_eq (c := 0) (R := 1) one_ne_zero hd
  simp only [circleMap_zero, he]

/-- The first `m` sites are pairwise distinct. -/
public lemma site_inj (j m : ℕ) : InjOn (site j m) (Iio m) := by
  intro k hk l hl he
  have hk' := angle_range hk
  have hl' := angle_range hl
  have h' := congrArg (coord j) he
  simp only [coord_site] at h'
  have h := angle_inj (by rw [abs_lt]; constructor <;> linarith [hk'.1, hk'.2, hl'.1, hl'.2]) h'
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  exact_mod_cast mul_right_cancel₀ (show (2 : ℝ) * π / m ≠ 0 by positivity) h

private lemma radial_square (h : coord j z = (y : ℂ) * exp (x * I)) :
    (‖z‖ / radius j) ^ 2 = 1 + (2 / 3 : ℝ) ^ 2 * y ^ 2 + 2 * (2 / 3) * Real.cos x * y := by
  have he : z = center j * (1 + (2 / 3 : ℂ) * (y * exp (x * I))) := by
    rw [← h, coord, mul_add, mul_one, ← mul_assoc, mul_comm (center j) (2 / 3), ← arm,
      mul_div_cancel₀ _ (arm_ne j)]
    ring
  rw [he, norm_mul, norm_center, mul_div_cancel_left₀ _ (radius_pos j).ne',
    ← normSq_eq_norm_sq, normSq_add, normSq_one, normSq_eq_norm_sq]
  simp only [norm_mul, norm_div, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, mul_one,
    one_mul, Complex.conj_re, mul_pow, sq_abs]
  norm_num [div_re, div_im, mul_re, mul_im, exp_ofReal_mul_I_re]
  ring

/-- For positive observation radius, grid membership for an index below `m` is equivalent
to strict inclusion of its site in the observation disk. -/
public lemma grid_iff (hr : 0 < r) (hk : k < m) :
    k ∈ grid m (threshold j r) ↔ ‖site j m k‖ < r := by
  have he := radial_square (j := j) (y := 1) (x := angle m k) (z := site j m k) (by simp)
  simp only [one_pow, mul_one] at he
  rw [grid, Finset.mem_filter, Finset.mem_range, and_iff_right hk, ← he, threshold]
  have hp := radius_pos j
  rw [sq_lt_sq₀ (by positivity) (by positivity), div_lt_div_iff_of_pos_right hp]

private lemma phase_eq (w : ℂ) : (‖w‖ : ℂ) * exp (phase w * I) = w := by
  unfold phase
  split
  · exact norm_mul_exp_arg_mul_I w
  push_cast
  rw [add_mul, exp_periodic, norm_mul_exp_arg_mul_I]

/-- The half-open sectors are measurable. -/
public lemma measurableSet_sheet (j m k : ℕ) : MeasurableSet (sheet j m k) := by
  have hc : Measurable (coord j) := (show Continuous (coord j) by unfold coord; fun_prop).measurable
  have hp : Measurable phase := Measurable.ite (measurable_arg (measurableSet_Ici (a := 0)))
    measurable_arg (measurable_arg.add_const _)
  exact (hc (measurableSet_singleton (0 : ℂ)).compl).inter ((hp.comp hc) measurableSet_Ico)

private lemma sheet_angle (hm : 0 < m) (w : ℂ) :
    ∃ k < m, phase w ∈ Ico (angle m k) (angle m (k + 1)) := by
  have ha : 0 ≤ phase w ∧ phase w < 2 * π := by
    unfold phase
    split <;> constructor <;> linarith [neg_pi_lt_arg w, arg_le_pi w, Real.pi_pos]
  let d := 2 * π / m
  have hd : 0 < d := by unfold d; positivity
  have hn := div_nonneg ha.1 hd.le
  refine ⟨⌊phase w / d⌋₊, (Nat.floor_lt hn).mpr ((div_lt_iff₀ hd).mpr ?_),
    (le_div_iff₀ hd).mp (Nat.floor_le hn), ?_⟩
  · unfold d
    rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
    exact ha.2
  · rw [angle, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)

/-- For `m ≥ 10²⁰`, if `‖z‖ < r` and the normalized radius on disk `j` differs from one
by at most `10⁻¹⁶`, then `z` belongs to a sheet whose grid index passes the squared
threshold `(r / radius j)² + 10⁻¹²`. -/
public lemma sheet_cover (hm : 10 ^ 20 ≤ m) (hz : ‖z‖ < r)
    (hl : 1 - 1 / 10 ^ 16 ≤ ‖coord j z‖) (hu : ‖coord j z‖ ≤ 1 + 1 / 10 ^ 16) :
    ∃ k ∈ grid m (threshold j r + 1 / 10 ^ 12), z ∈ sheet j m k := by
  obtain ⟨k, hk, h⟩ := sheet_angle (m := m) (by omega) (coord j z)
  refine ⟨k, mem_grid_enlarge hm hk h hl hu ?_, norm_pos_iff.mp (by linarith), h⟩
  rw [← radial_square (j := j) (phase_eq (coord j z)).symm, threshold]
  have hp := radius_pos j
  gcongr

private lemma power_phase (w : ℂ) (m : ℕ) :
    w ^ m = (‖w‖ : ℂ) ^ m * exp (((m : ℝ) * phase w : ℝ) * I) := by
  push_cast
  rw [mul_assoc, exp_nat_mul, ← mul_pow, phase_eq]

/-- The normalized power with positive exponent is injective on each half-open sheet. -/
public lemma power_inj (j k : ℕ) (hm : 0 < m) : InjOn (power j m) (sheet j m k) := by
  rintro z ⟨hz, hz₁, hz₂⟩ w ⟨_, hw₁, hw₂⟩ h
  unfold power at h
  have hn := congrArg norm h
  rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne'] at hn
  rw [power_phase, power_phase (coord j w), ← hn] at h
  have he := mul_left_cancel₀ (pow_ne_zero m (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))) h
  have hw : angle m (k + 1) - angle m k = 2 * π / m := by
    simp [angle, add_mul]
  have hd : |(m : ℝ) * phase (coord j z) - m * phase (coord j w)| < 2 * π := by
    rw [← mul_sub, mul_comm, abs_mul, Nat.abs_cast, ← lt_div_iff₀ (by positivity : (0 : ℝ) < m),
      abs_lt]
    constructor <;> linarith
  have ha := mul_left_cancel₀ (by positivity : (m : ℝ) ≠ 0) (angle_inj hd he)
  have hc : coord j z = coord j w := by
    rw [← phase_eq (coord j z), hn, ha, phase_eq]
  exact sub_left_inj.mp ((div_left_inj₀ (arm_ne j)).mp hc)

end AlternatingValence
