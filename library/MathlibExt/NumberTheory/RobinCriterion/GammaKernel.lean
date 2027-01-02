/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.CriticalSums
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# The gamma contribution to the smoothed explicit formula

For real `s > 1` the logarithmic derivative of the polynomial prefactor of xi absorbs the
first term of the digamma recurrence. Subtracting the value at three halves leaves a
convergent series of rational functions.
-/

namespace MetaMathlibExt.Robin

private theorem gamma_factor {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gammaℝ z ∧
      logDeriv Complex.Gammaℝ z =
        (Complex.digamma (z / 2 + 1) - Complex.log Real.pi) / 2 - 1 / z := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hn : ∀ m : ℕ, z / 2 ≠ -↑m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have h := hasDerivAt_id' z
  have ha := (h.neg.div_const 2).const_cpow (Or.inl hp)
  have hb := (Complex.differentiableAt_Gamma _ hn).hasDerivAt.comp z (h.div_const 2)
  have hc := ha.mul hb
  change HasDerivAt Complex.Gammaℝ _ z at hc
  refine ⟨hc.differentiableAt, ?_⟩
  have hg := Complex.Gamma_ne_zero_of_re_pos (s := z / 2)
    (by simpa using div_pos hz (show (0 : ℝ) < 2 by norm_num))
  have hpow : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  rw [Complex.digamma_apply_add_one _ hn, Complex.digamma_def,
    logDeriv_apply, hc.deriv, Complex.Gammaℝ_def, logDeriv_apply]
  simp only [Function.comp_apply, Pi.neg_apply]
  field_simp
  ring

private theorem xi_derivative {z : ℂ} (hz : 1 < z.re) :
    logDeriv RiemannXi.riemannXi z =
      1 / (z - 1) + (Complex.digamma (z / 2 + 1) - Complex.log Real.pi) / 2 +
        logDeriv riemannZeta z := by
  have hp : 0 < z.re := by linarith
  have h0 : z ≠ 0 := fun h => by simp [h] at hp
  have h1 : z ≠ 1 := fun h => by simp [h] at hz
  let p := fun s : ℂ => s * (s - 1) / 2
  have he : RiemannXi.riemannXi =ᶠ[nhds z] p * (Complex.Gammaℝ * riemannZeta) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hp),
      eventually_ne_nhds h1] with w hw hw'
    exact xi_factor hw hw'
  have h := hasDerivAt_id' z
  have hd := (h.mul (h.sub_const 1)).div_const 2
  have hn : p z ≠ 0 := div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num)
  obtain ⟨hg, heq⟩ := gamma_factor hp
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hp
  have hZ := riemannZeta_ne_zero_of_one_le_re hz.le
  have hdZ := differentiableAt_riemannZeta h1
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_mul (g := Complex.Gammaℝ * riemannZeta) z hn
    (mul_ne_zero hG hZ)
    hd.differentiableAt (hg.mul hdZ), logDeriv_mul z hG hZ hg hdZ, heq]
  change HasDerivAt p _ z at hd
  rw [logDeriv_apply, hd.deriv]
  unfold p
  have := sub_ne_zero.mpr h1
  field_simp
  ring

private theorem gamma_series {s : ℝ} (hs : 1 < s) :
    HasSum (fun j : ℕ => (s - 1) / ((2 * (j + 1 : ℝ) + 1) * (2 * (j + 1 : ℝ) + s)))
      ((Complex.digamma (s / 2 + 1) - Complex.digamma (1 / 2 + 1)) / 2).re := by
  have h := ((Complex.hasSum_digamma_series (s / 2 + 1) (by simp; linarith)).sub
    (Complex.hasSum_digamma_series (1 / 2 + 1) (by norm_num))).div_const 2
  rw [add_sub_add_right_eq_sub] at h
  refine (Complex.reCLM.hasSum h).congr_fun ?_
  intro j
  have h0 : 0 < s := by linarith
  have hn : 2 * (j + 1 : ℂ) + s ≠ 0 := by
    exact_mod_cast (by positivity : 2 * (j + 1 : ℝ) + s ≠ 0)
  have hm : 2 * (j + 1 : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : 2 * (j + 1 : ℝ) + 1 ≠ 0)
  simp only [Complex.digammaSeriesTerm, Complex.reCLM_apply, sub_sub_sub_cancel_left]
  rw [← Complex.ofReal_re ((s - 1) / _)]
  congr 1
  push_cast
  rw [show (j : ℂ) + (s / 2 + 1) = (2 * (j + 1 : ℂ) + s) / 2 by ring,
    show (j : ℂ) + (1 / 2 + 1) = (2 * (j + 1 : ℂ) + 1) / 2 by ring]
  field_simp
  ring

private theorem shifted_digamma {s : ℝ} (hs : 1 < s) :
    ((Complex.digamma (s / 2 + 1) - Complex.digamma (1 / 2 + 1)) / 2).re =
      (logDeriv RiemannXi.riemannXi s).re - (logDeriv riemannZeta s).re -
        (1 / (s - 1) + 1 - Real.log (4 * Real.pi) / 2 - Real.eulerMascheroniConstant / 2) := by
  have hn : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -↑m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [xi_derivative (show 1 < (s : ℂ).re from hs), Complex.digamma_apply_add_one _ hn,
    Complex.digamma_one_half, Real.log_mul (by norm_num) Real.pi_pos.ne',
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    show Complex.log 2 = ↑(Real.log 2) by rw [Complex.ofReal_log (by norm_num)]; norm_num,
    ← Complex.ofReal_log Real.pi_pos.le,
    show (1 / ((s : ℂ) - 1)) = ↑(1 / (s - 1) : ℝ) by push_cast; rfl]
  simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_im]
  norm_num [Complex.div_ofNat_re]
  ring

/-- For real `s > 1`, the sum from `m = 1` of `1/(s(2m+1)(2m+s))`, expressed
through the logarithmic derivatives of xi and zeta. -/
public theorem gammaKernel_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun j : ℕ => 1 / (s * (2 * (j + 1 : ℝ) + 1) * (2 * (j + 1 : ℝ) + s)))
      (((logDeriv RiemannXi.riemannXi s).re - (logDeriv riemannZeta s).re -
        (1 / (s - 1) + 1 - Real.log (4 * Real.pi) / 2 - Real.eulerMascheroniConstant / 2)) /
        (s * (s - 1))) := by
  rw [← shifted_digamma hs]
  refine ((gamma_series hs).div_const (s * (s - 1))).congr_fun ?_
  intro j
  have : 0 < s - 1 := by linarith
  have : 0 < s := by linarith
  field_simp

end MetaMathlibExt.Robin
