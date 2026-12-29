/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Window
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shell
public import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local control of the smoothed alternating polynomial

Form a packet of translated bumps in the frequency variable. Plancherel controls the
second moment near its center, and the length of its support gives a pointwise estimate.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Complex MeasureTheory Finset
open scoped Real FourierTransform SchwartzMap

/-- The signed coefficient with smooth cutoff at `32 T` and critical-line weight. -/
@[expose] public def coeff (T : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * ↑(cutoff (n / (32 * T)) / Real.sqrt n)

/-- The polynomial with coefficients `coeff T` and phase `exp(i t log n)`.
The sign convention for `DirichletPolynomial.value` calls for argument `-t`. -/
@[expose] public def polynomial (T t : ℝ) : ℂ :=
  DirichletPolynomial.value ⌊64 * T⌋₊ (coeff T) (-t)

/-- A single term of the polynomial, including its phase. -/
@[expose] public def term (T t : ℝ) (n : ℕ) : ℂ :=
  coeff T n * cexp (↑(t * Real.log n) * I)

/-- For all real `T, t`, the polynomial equals the sum of `term T t n` over the
positive indices through `⌊64 T⌋₊`. -/
public lemma polynomial_eq (T t : ℝ) :
    polynomial T t = ∑ n ∈ Icc 1 ⌊64 * T⌋₊, term T t n := by
  unfold polynomial DirichletPolynomial.value term
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Complex.ofReal_neg, Complex.ofReal_mul]
  congr 2
  ring

/-- For every real `T`, the smoothed polynomial is continuous in its real argument. -/
public lemma continuous_polynomial (T : ℝ) : Continuous (polynomial T) := by
  simp_rw [show polynomial T = fun t ↦ ∑ n ∈ Icc 1 ⌊64 * T⌋₊, term T t n from
    funext (polynomial_eq T)]
  unfold term
  fun_prop

/-- The frequency packet with window scale `G` and time center `t`. -/
@[expose] public def packet (T G t : ℝ) : 𝓢(ℝ, ℂ) :=
  ∑ n ∈ Icc 1 ⌊64 * T⌋₊, term T t n • windowAt (G * Real.log n / (2 * π))

/-- The squared integral norm of the packet, without the time-scale factor `G`. -/
@[expose] public def energy (T G t : ℝ) : ℝ := ∫ x : ℝ, ‖packet T G t x‖ ^ 2

/-- At frequency `w`, the Fourier transform of `packet T G t` equals the polynomial at
`t + G w` times the Fourier transform of `windowAt 0` at `w`, by `windowAt_fourier`. -/
public lemma packet_fourier (T G t w : ℝ) :
    𝓕 (packet T G t) w = polynomial T (t + G * w) * 𝓕 (windowAt 0) w := by
  rw [packet, FourierTransform.fourier_sum, _root_.sum_apply, polynomial_eq, sum_mul]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [FourierTransform.fourier_smul, _root_.smul_apply, smul_eq_mul, windowAt_fourier, term,
    term, ← mul_assoc, mul_assoc (coeff T n), ← Complex.exp_add, ← add_mul, ← ofReal_add]
  have hp := Real.pi_pos
  rw [show t * Real.log n + 2 * π * (G * Real.log n / (2 * π)) * w =
    (t + G * w) * Real.log n by field_simp]

private lemma point (T G t : ℝ) {w : ℝ} (hw : |w| ≤ 2) :
    ‖polynomial T (t + G * w)‖ ≤ ‖𝓕 (packet T G t) w‖ := by
  rw [packet_fourier, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_fourier_windowAt hw)

/-- For `G > 0` and real `T, t`, the integral of the squared norm of `polynomial T`
from `t - G/2` to `t + G/2` is at most `G * energy T G t`. -/
public lemma polynomial_second {G : ℝ} (hG : 0 < G) (T t : ℝ) :
    (∫ v in (t - G / 2)..(t + G / 2), ‖polynomial T v‖ ^ 2) ≤ G * energy T G t := by
  let f := fun v ↦ ‖polynomial T v‖ ^ 2
  have he := intervalIntegral.integral_comp_add_mul (a := -(1 / 2)) (b := 1 / 2) f hG.ne' t
  rw [show t + G * -(1 / 2) = t - G / 2 by ring,
    show t + G * (1 / 2) = t + G / 2 by ring, smul_eq_mul] at he
  rw [← inv_mul_le_iff₀ hG]
  change G⁻¹ * (∫ x in (t - G / 2)..(t + G / 2), f x) ≤ _
  rw [← he, energy, ← SchwartzMap.integral_norm_sq_fourier]
  have hle : -(1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hi : Integrable (fun x : ℝ ↦ ‖𝓕 (packet T G t) x‖ ^ 2) :=
    ((𝓕 (packet T G t)).memLp ↑(2 : ℕ)).integrable_norm_pow (by decide)
  have hf : Continuous f := (continuous_polynomial T).norm.pow 2
  refine le_trans (intervalIntegral.integral_mono_on hle
    ((hf.comp (show Continuous (fun x : ℝ ↦ t + G * x) by fun_prop)).intervalIntegrable _ _)
    hi.intervalIntegrable ?_) ?_
  · intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (point T G t
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)) 2
  · rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)

private lemma fourier_sq (f : 𝓢(ℝ, ℂ)) {B : ℝ} (hB : 0 < B)
    (hs : ∀ x : ℝ, B < |x| → f x = 0) (w : ℝ) :
    ‖𝓕 f w‖ ^ 2 ≤ 2 * B * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let S := Set.Icc (-B) B
  let m := ∫ x : ℝ, ‖f x‖
  have hm : (∫ x in S, ‖f x‖) = m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hs x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)), norm_zero]
  have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) :=
    (f.memLp ↑(2 : ℕ)).integrable_norm_pow (by decide)
  have hbound (c : ℝ) : 2 * c * m ≤ (∫ x : ℝ, ‖f x‖ ^ 2) + 2 * B * c ^ 2 := by
    have hc : IntegrableOn (fun _ : ℝ ↦ c ^ 2) S :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h := integral_mono ((f.integrable.norm.integrableOn (s := S)).const_mul (2 * c))
      (hsq.integrableOn.add hc) (fun x ↦ by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖f x‖ - c)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, hm, integral_add hsq.integrableOn hc,
      setIntegral_const, smul_eq_mul] at h
    have hv : volume.real S = 2 * B := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith)]
      ring
    rw [hv] at h
    exact h.trans (add_le_add_left (setIntegral_le_integral hsq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)) _)
  rw [SchwartzMap.fourier_coe]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm _ _) 2).trans ?_
  have hb := hbound (m / (2 * B))
  field_simp at hb
  change m ^ 2 ≤ _
  linarith

private lemma packet_support {T G L : ℝ} (hT : 1 ≤ T) (hG : 1 ≤ G) (hL : 1 ≤ L)
    (hl : Real.log (64 * T) ≤ L) (t x : ℝ) (hx : 2 * G * L < |x|) : packet T G t x = 0 := by
  rw [packet, _root_.sum_apply]
  refine sum_eq_zero fun n hn ↦ ?_
  have h0 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have h1 : (n : ℝ) ≤ 64 * T := (Nat.le_floor_iff (by positivity : 0 ≤ 64 * T)).mp
    (mem_Icc.mp hn).2
  have hlog := Real.log_nonneg h0
  have hlog' := (Real.log_le_log (zero_lt_one.trans_le h0) h1).trans hl
  have hg0 := zero_lt_one.trans_le hG
  have hl0 := zero_lt_one.trans_le hL
  have hm : |G * Real.log n / (2 * π)| ≤ G * L := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (mul_le_mul_of_nonneg_left hlog' hg0.le)
  have ht := abs_sub (x + G * Real.log n / (2 * π)) (G * Real.log n / (2 * π))
  rw [add_sub_cancel_right] at ht
  have he : 1 / 100 ≤ |x + G * Real.log n / (2 * π)| := by
    linarith [one_le_mul_of_one_le_of_one_le hG hL]
  rw [_root_.smul_apply, windowAt_zero he, smul_zero]

/-- **Pointwise control by the packet energy.** Suppose `T` and `G` are at least one
and `L` is at least both one and `log (64 T)`. At every point within `G/2` of `t`, the
square of the norm of the smoothed polynomial is at most `4 G L` times its packet energy. -/
public lemma polynomial_pointwise {T G L t v : ℝ} (hT : 1 ≤ T) (hG : 1 ≤ G) (hL : 1 ≤ L)
    (hl : Real.log (64 * T) ≤ L) (hv : v ∈ Set.Icc (t - G / 2) (t + G / 2)) :
    ‖polynomial T v‖ ^ 2 ≤ 4 * G * L * energy T G t := by
  have hg0 := zero_lt_one.trans_le hG
  have hl0 := zero_lt_one.trans_le hL
  let w := (v - t) / G
  have hw : |w| ≤ 2 := by
    rw [show w = _ from rfl, abs_div, abs_of_pos hg0, div_le_iff₀ hg0, abs_le]
    constructor <;> linarith [hv.1, hv.2]
  have hp := point T G t hw
  rw [show t + G * w = v by unfold w; field_simp; ring] at hp
  refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
  rw [show 4 * G * L = 2 * (2 * G * L) by ring]
  exact fourier_sq _ (by positivity) (packet_support hT hG hL hl t) w

end MetaMathlibExt.ZetaTwelfthMoment
