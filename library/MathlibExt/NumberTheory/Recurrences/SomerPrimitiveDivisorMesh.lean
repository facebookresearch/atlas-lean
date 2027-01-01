/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Rational mesh for powers on the unit circle

For a complex number `z` of norm one, every power trace has norm at most two.
If `n > 0` and `|z^n - 1| ≤ δ ≤ 1/2`, there is an integer `m` with `|m| ≤ n`
such that `wave((mr + ns)/n)` approximates the power trace at `r` within `8δ`
for all natural numbers `r ≤ n` and `s`. The traces are distinct if no positive
power of `z` equals one.

Two complex numbers whose products with the same nonzero integer `b` are integers
coincide if both lie within `ε` of one value and `2 |b| ε < 1`.
-/

namespace MetaMathlibExt.Somer

open Complex
open scoped Real

/-- For a complex number `z` and natural number `r`, the sum of `z^r` and its reciprocal. -/
@[expose] public noncomputable def powerTrace (z : ℂ) (r : ℕ) : ℂ := z ^ r + (z ^ r)⁻¹

/-- If `z` is a nonzero complex number and no positive power equals one, its
power traces at distinct natural indices are distinct. -/
public theorem powerTrace_injective {z : ℂ} (hz : z ≠ 0) (ho : ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    Function.Injective (powerTrace z) := by
  suffices h : ∀ r s : ℕ, r < s → powerTrace z r ≠ powerTrace z s by
    intro r s he
    exact le_antisymm (not_lt.mp fun hl ↦ h s r hl he.symm) (not_lt.mp fun hl ↦ h r s hl he)
  intro r s hrs he
  have hne : z ^ r ≠ z ^ s := by
    intro h
    apply ho (s - r) (by omega)
    apply mul_right_cancel₀ (pow_ne_zero r hz)
    rw [← pow_add, Nat.sub_add_cancel hrs.le, one_mul, h]
  apply ho (r + s) (by omega)
  rw [pow_add]
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  unfold powerTrace at he
  have hr := pow_ne_zero r hz
  have hs := pow_ne_zero s hz
  field_simp at he
  linear_combination he

/-- For a complex number of norm one, every power trace has norm at most two. -/
public theorem norm_powerTrace_le {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) : ‖powerTrace z r‖ ≤ 2 := by
  exact (norm_add_le _ _).trans (by simp [norm_pow, hz]; norm_num)

/-- The sum of the complex exponentials at `2πiw` and `-2πiw`. -/
@[expose] public noncomputable def wave (w : ℂ) : ℂ :=
  exp (w * (2 * π * I)) + exp (-(w * (2 * π * I)))

/-- If the complex argument has norm at most `D`, the wave has norm at most
`2 exp(8D)`. -/
public theorem norm_wave_le {w : ℂ} {D : ℝ} (hw : ‖w‖ ≤ D) :
    ‖wave w‖ ≤ 2 * Real.exp (8 * D) := by
  have h : ‖w * (2 * π * I)‖ ≤ 8 * D := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four (norm_nonneg w)]
  have he (x : ℂ) (hx : ‖x‖ ≤ 8 * D) : ‖exp x‖ ≤ Real.exp (8 * D) := by
    rw [norm_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_re_le_norm _).trans hx)
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (he _ h) (he _ (by rwa [norm_neg])))

/-- For every integer `x` and natural number `n`, the wave at `x/n` has norm
at most two, including the case `n = 0` with Lean's division by zero. -/
public theorem norm_wave_node_le (x : ℤ) (n : ℕ) : ‖wave (x / (n : ℂ))‖ ≤ 2 := by
  unfold wave
  rw [exp_neg]
  have h : ‖exp ((x : ℂ) / n * (2 * π * I))‖ = 1 := by
    rw [norm_exp]; simp
  exact (norm_add_le _ _).trans (by rw [norm_inv, h]; norm_num)

private lemma exp_shift {u v : ℂ} (hu : ‖exp u‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖exp (u + v) - exp u‖ ≤ 2 * ‖v‖ := by
  rw [exp_add, ← mul_sub_one, norm_mul, hu, one_mul]
  exact norm_exp_sub_one_le hv

/-- For `z` of norm one, a positive integer `n`, and `|z^n - 1| ≤ δ ≤ 1/2`, there
exists an integer `m` with `|m| ≤ n` such that for all natural numbers `r ≤ n` and
`s`, the wave at `(mr + ns)/n` differs from the power trace at `r` by at most `8δ`. -/
public theorem exists_mesh {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hc : ‖z ^ n - 1‖ ≤ δ) :
    ∃ m : ℤ, ‖(m : ℂ)‖ ≤ n ∧ ∀ r s : ℕ, r ≤ n →
      ‖wave (((m * r + (n : ℤ) * s : ℤ) : ℂ) / n) - powerTrace z r‖ ≤ 8 * δ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  let η := log (z ^ n)
  have he : ‖η‖ ≤ 2 * δ := by
    have h := norm_log_one_add_half_le_self (hc.trans hδ)
    rw [add_sub_cancel] at h
    dsimp [η]; linarith [norm_nonneg (z ^ n - 1)]
  have hlog : exp ((n : ℂ) * log z) = exp η := by
    rw [exp_nat_mul, exp_log hz0, exp_log (pow_ne_zero _ hz0)]
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp hlog
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨m, ?_, ?_⟩
  · have h := congrArg im hm
    simp only [mul_im, mul_re, natCast_re, natCast_im, intCast_re, intCast_im, add_im, ofReal_re,
      ofReal_im, I_re, I_im, re_ofNat, im_ofNat, log_im] at h
    rw [norm_intCast, abs_le]
    have h1 := abs_le.mp (abs_arg_le_pi z)
    have h2 := abs_le.mp ((abs_im_le_norm η).trans he)
    constructor <;> apply le_of_mul_le_mul_right _ Real.pi_pos <;>
      nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg (α := ℝ) n)]
  intro r s hr
  let u := (r : ℂ) * log z
  let v := -((r : ℂ) / n * η)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have harg : (((m * r + (n : ℤ) * s : ℤ) : ℂ) / n) * (2 * π * I) =
      u + v + ((s : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    dsimp [u, v]
    field_simp
    linear_combination -(r : ℂ) * hm
  have hu : exp u = z ^ r := by rw [show u = _ from rfl, exp_nat_mul, exp_log hz0]
  have hu1 : ‖exp u‖ = 1 := by rw [hu, norm_pow, hz, one_pow]
  have hv : ‖v‖ ≤ 2 * δ := by
    dsimp [v]
    rw [norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
      (by exact_mod_cast hr))).trans he
  have hv1 : ‖v‖ ≤ 1 := by linarith
  rw [wave, harg, exp_neg, exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← exp_neg,
    powerTrace, ← hu, ← exp_neg, neg_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have ha := exp_shift hu1 hv1
  have hb := exp_shift (u := -u) (v := -v) (by rw [exp_neg, norm_inv, hu1, inv_one])
    (by rwa [norm_neg])
  rw [norm_neg v] at hb
  linarith

/-- Suppose `b` is a nonzero integer and there exist integers equal to `b x` and
`b y`. If the complex numbers `x,y` are each within `ε` of the same complex number
and `2 |b| ε < 1`, then `x = y`. -/
public theorem eq_of_close_traces {x y t : ℂ} {b : ℤ} (hb : b ≠ 0)
    (hx : ∃ a : ℤ, (b : ℂ) * x = a) (hy : ∃ a : ℤ, (b : ℂ) * y = a)
    {ε : ℝ} (he : ‖(b : ℂ)‖ * (ε + ε) < 1) (hx' : ‖t - x‖ ≤ ε) (hy' : ‖t - y‖ ≤ ε) : x = y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨c, hc⟩ := hy
  have h : ‖x - y‖ ≤ ε + ε := by
    rw [← sub_sub_sub_cancel_left y x t]
    exact (norm_sub_le _ _).trans (add_le_add hy' hx')
  have hlt := (mul_le_mul_of_nonneg_left h (norm_nonneg (b : ℂ))).trans_lt he
  rw [← norm_mul, mul_sub, ha, hc, ← Int.cast_sub, norm_intCast] at hlt
  have e : a - c = 0 := by
    by_contra hn
    exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hn)
  exact mul_left_cancel₀ (show (b : ℂ) ≠ 0 by exact_mod_cast hb)
    (ha.trans ((congrArg Int.cast (sub_eq_zero.mp e)).trans hc.symm))

end MetaMathlibExt.Somer
