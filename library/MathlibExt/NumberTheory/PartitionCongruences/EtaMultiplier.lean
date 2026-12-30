/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic

/-!
# An integer recursion for the eta multiplier

For a determinant-one matrix with positive lower left entry, split off
a translation and an inversion. Rounding the quotient upwards keeps
the new lower left entry nonnegative. The denominator of each step
then has nonnegative imaginary part, so the principal square roots
multiply without a change of sign.
-/

open Complex hiding eta
open ModularForm
open scoped Real

namespace MathlibExt.PartitionCongruences.Eta

/-- The phase `exp(π i k / 12)` indexed by an integer. -/
@[expose] public noncomputable def phase (k : ℤ) : ℂ :=
  exp (k * (π * I / 12))

/-- The phases multiply on addition of the indices. -/
public theorem phase_add (i j : ℤ) : phase (i + j) = phase i * phase j := by
  simp only [phase, Int.cast_add, add_mul, exp_add]

/-- Congruence of indices modulo 24 implies equality of phases. -/
public theorem phase_eq {i j : ℤ} (h : (i - j) % 24 = 0) : phase i = phase j := by
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
  rw [show i = j + 24 * n by omega, phase_add]
  have e : phase (24 * n) = 1 := by
    rw [phase, show ((↑(24 * n : ℤ) : ℂ) * (π * I / 12)) = n * (2 * π * I) by
      push_cast; ring, exp_int_mul, exp_two_pi_mul_I, one_zpow]
  rw [e, mul_one]

/-- Multiplying an index by a natural number raises the phase to that power. -/
public theorem phase_pow (n : ℕ) (k : ℤ) : phase k ^ n = phase (n * k) := by
  rw [phase, phase, ← exp_nat_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- Translation of the eta product by any integer supplies the corresponding phase. -/
public theorem translate (n : ℤ) (z : ℂ) :
    eta (z + n) = phase n * eta z := by
  have e : exp (2 * π * I * (z + n)) = exp (2 * π * I * z) := by
    rw [mul_add, exp_add, mul_comm _ (n : ℂ), exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]
  simp only [eta, eta_q_eq_pow, Function.Periodic.qParam, ofReal_ofNat, phase, e]
  rw [← mul_assoc, ← exp_add]
  congr 2
  ring

/-- Write `ModularForm.eta_comp_eq_csqrt_I_inv` using the phase of index
`-3` at an argument in the upper half-plane. -/
private theorem inversion {z : ℂ} (h : 0 < z.im) :
    eta (-1 / z) = phase (-3) * (sqrt z * eta z) := by
  have hI : (sqrt I)⁻¹ = phase (-3) := by
    rw [Complex.sqrt, cpow_def_of_ne_zero I_ne_zero, log_I, ← exp_neg, phase]
    push_cast
    congr 1
    ring
  simpa [hI] using eta_comp_eq_csqrt_I_inv (show z ∈ {z : ℂ | 0 < z.im} from h)

private theorem sqrt_product {u v : ℂ} (hu : 0 < u.im) (hv : 0 ≤ v.im)
    (hp : 0 < (u * v).im) : sqrt (u * v) = sqrt u * sqrt v := by
  apply Complex.mul_cpow
  have hu' := arg_nonneg_iff.mpr hu.le
  have hv' := arg_nonneg_iff.mpr hv
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  by_contra! h
  have hl := arg_nonneg_iff.mpr hp.le
  rw [arg_mul_of_pi_lt h] at hl
  have hn : u.arg ≠ π := fun he ↦ hu.ne' (arg_eq_pi_iff.mp he).2
  linarith [lt_of_le_of_ne u.arg_le_pi hn, v.arg_le_pi]

private theorem remainder (a c : ℤ) (hc : 0 < c) :
    0 ≤ -((-a) / c) * c - a ∧ -((-a) / c) * c - a < c := by
  have e : -((-a) / c) * c - a = (-a) % c := by
    linear_combination -(Int.emod_add_mul_ediv (-a) c)
  rw [e]
  exact ⟨Int.emod_nonneg _ hc.ne', Int.emod_lt_of_pos _ hc⟩

/-- The successive upper quotients for a normalized eta transformation.
One iteration at a positive lower left entry `c` replaces it by the
remainder of `-a` modulo `c`. A budget greater than `c` suffices.
The value at budget zero is unused in the transformation formula. -/
@[expose] public def index : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | n + 1, a, b, c, d =>
    if c = 0 then b else
      let q := -((-a) / c)
      q - 3 + index n c d (q * c - a) (q * d - b)

private theorem lower_pos (a b c d : ℤ) (hc : 0 < c) (hd : a * d - b * c = 1)
    (q : ℤ) (hq : q * c - a = 0) : q * d - b = 1 := by
  have e : c * (q * d - b) = 1 := by linear_combination hd + d * hq
  have : c ∣ 1 := ⟨_, e.symm⟩
  have ec : c = 1 := le_antisymm (Int.le_of_dvd one_pos this) hc
  rwa [ec, one_mul] at e

private theorem positive_imag (a b c d : ℤ) {z : ℂ} (hz : 0 < z.im)
    (hd : a * d - b * c = 1) (hn : (c : ℂ) * z + d ≠ 0) :
    0 < ((a * z + b) / (c * z + d)).im := by
  have hr : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hd
  rw [div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr hn)
  suffices h : ((a : ℂ) * z + b).im * (c * z + d).re -
      ((a : ℂ) * z + b).re * (c * z + d).im = z.im by rwa [h]
  simp only [add_im, add_re, mul_im, mul_re, intCast_re, intCast_im]
  linear_combination z.im * hr

/-- For an integral determinant-one matrix with `c ≥ 0` and `d = 1` when
`c = 0`, the phase given by the recursion at any budget larger than `c`
and the principal square root of `cz+d` give the transformation factor
of eta on the upper half-plane. -/
public theorem transform (n : ℕ) (a b c d : ℤ) (hd : a * d - b * c = 1)
    (hc : 0 ≤ c) (hs : c = 0 → d = 1) (hf : c < n) {z : ℂ} (hz : 0 < z.im) :
    eta ((a * z + b) / (c * z + d)) =
      phase (index n a b c d) * (sqrt (c * z + d) * eta z) := by
  induction n generalizing a b c d with
  | zero => omega
  | succ n ih =>
    by_cases h : c = 0
    · subst c
      specialize hs rfl
      subst d
      simp only [mul_one, mul_zero, sub_zero] at hd
      subst a
      simpa [index, Complex.sqrt] using translate b z
    have hc' : 0 < c := by omega
    let q := -((-a) / c)
    let r := q * c - a
    let s := q * d - b
    have hr : 0 ≤ r ∧ r < c := remainder a c hc'
    have hs' : r = 0 → s = 1 := lower_pos a b c d hc' hd q
    have hd' : c * s - d * r = 1 := by
      unfold r s
      linear_combination hd
    let u : ℂ := c * z + d
    let v : ℂ := r * z + s
    have hu : 0 < u.im := by simpa [u] using mul_pos (Int.cast_pos.mpr hc' : (0:ℝ) < c) hz
    have hv : 0 ≤ v.im := by
      simpa [v] using mul_nonneg (Int.cast_nonneg hr.1 : (0:ℝ) ≤ r) hz.le
    have un : u ≠ 0 := fun he ↦ by simp [he] at hu
    have vn : v ≠ 0 := by
      rcases hr.1.eq_or_lt with he | he
      · simp [v, hs' he.symm, he.symm]
      · have hp : 0 < v.im := by simpa [v] using mul_pos (Int.cast_pos.mpr he : (0:ℝ) < r) hz
        exact fun he' ↦ by simp [he'] at hp
    have hp : 0 < (u / v).im := positive_imag c d r s hz hd' vn
    have hm : u / v * v = u := div_mul_cancel₀ _ vn
    have he : (a * z + b) / u = -1 / (u / v) + q := by
      rw [div_div_eq_mul_div, div_add' _ _ _ un]
      congr 1
      unfold u v r s
      push_cast
      ring
    have hi : eta (u / v) = phase (index n c d r s) * (sqrt v * eta z) :=
      ih c d r s hd' hr.1 hs' (by omega)
    have ht : sqrt u = sqrt (u / v) * sqrt v := by
      simpa only [hm] using sqrt_product hp hv (by rw [hm]; exact hu)
    have hi' : index (n + 1) a b c d = q + -3 + index n c d r s := by
      simp only [index, ite_eq_right h, q, r, s, sub_eq_add_neg]
    change eta ((a * z + b) / u) = _ * (sqrt u * eta z)
    rw [he, translate, inversion hp, hi, hi', phase_add, phase_add, ht]
    ring

end MathlibExt.PartitionCongruences.Eta
