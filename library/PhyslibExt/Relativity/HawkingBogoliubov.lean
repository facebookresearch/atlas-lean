/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.Gamma.ComplexLaplace
import MathlibExt.Analysis.SpecialFunctions.Gamma.ImaginaryAxisProduct

/-!
# Bogoliubov integrals and Planck emission spectrum in Hawking radiation

For the damped exponential-peeling model `u(v) = -κ⁻¹ log((v_H - v) / A)` on `v < v_H`
(`κ > 0`, `A > 0`), the positive- and negative-frequency mode-overlap integrals with incoming
modes of frequency `ω' > 0` evaluate in closed form via the complex Gamma function, yield a
Boltzmann ratio `exp(-2 π ω / κ)` independent of `ω'` and `A`, and yield the algebraic
Planck/Bose–Einstein occupation weight `Γ / (exp(2 π ω / κ) - 1) > 0`.

## i. Overview

The analytic core of Hawking's 1975 derivation evaluates the damped Laplace–Mellin integrals
`I_α(ω, ω', κ, A, ε) = ∫_{x > 0} (x / A)^{i ω / κ} exp(-(ε + i ω') x) dx` and
`I_β(ω, ω', κ, A, ε) = ∫_{x > 0} (x / A)^{i ω / κ} exp(-(ε - i ω') x) dx`
for `ω, ω', κ, A, ε > 0`, where `x = v_H - v`. Applying
`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` and reusing
`Complex.Gamma_one_add_mul_I_mul_Gamma_one_sub_mul_I` gives:

1. Exact closed-form evaluations and exact finite-`ε` squared moduli for all `ω, ω', κ, A, ε > 0`,
   with the affine horizon scale `A > 0` dropping out as a pure phase.
2. Exact `ε → 0⁺` squared moduli and the Boltzmann ratio
   `‖I_β‖² / ‖I_α‖² → exp(-2 π ω / κ)` independent of `ω'` and `A`.
3. Klein–Gordon normalized continuum spectral densities `alphaDensity ω ω' κ` and
   `betaDensity ω ω' κ` obeying `alphaDensity - betaDensity = (2 π κ ω')⁻¹` and
   `betaDensity / alphaDensity = exp(-2 π ω / κ)`.
4. A finite-band integral identity over `[a, a exp(2 π κ W)]` (`a, W > 0`, i.e., scaled
   logarithmic bandwidth `W = log(b / a) / (2 π κ)`), together with the algebraic deduction of
   the Planckian weight `Γ / (exp(2 π ω / κ) - 1) > 0` from `‖α‖² - ‖β‖² = Γ` and
   `‖β‖² = exp(-2 π ω / κ) ‖α‖²`.

## ii. Key results

- `HawkingRadiation.alphaIntegral_eq` and `HawkingRadiation.betaIntegral_eq`: closed-form
  evaluation of the damped Hawking Bogoliubov integrals.
- `HawkingRadiation.tendsto_bogoliubov_boltzmann_ratio`: the `ε → 0⁺` ratio
  `‖I_β‖² / ‖I_α‖² → exp(-2 π ω / κ)`.
- `HawkingRadiation.tendsto_alphaDensity`, `HawkingRadiation.tendsto_betaDensity`, and
  `HawkingRadiation.bogoliubov_density_identities`: exact `ε → 0⁺` Klein–Gordon spectral
  densities and their difference/ratio identities.
- `HawkingRadiation.integral_alphaDensity_betaDensity_band`: finite-band integral identity for
  `alphaDensity` and `betaDensity` over `[a, a exp(2 π κ W)]`.
- `HawkingRadiation.bogoliubov_planck_spectrum`: algebraic deduction of the Planckian weight
  `Γ / (exp(2 π ω / κ) - 1) > 0` from `‖α‖² - ‖β‖² = Γ` and `‖β‖² = exp(-2 π ω / κ) ‖α‖²`.

## iii. Table of contents

- A. Damped Hawking Bogoliubov integrals and `ε → 0⁺` limits
- B. Klein–Gordon spectral densities, finite-band integrals, and the Planck spectrum

## iv. References

S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics*
**43** (1975), 199–220, Section 2. https://doi.org/10.1007/BF02345020

R. M. Wald, "On particle creation by black holes", *Communications in Mathematical Physics*
**45** (1975), 9–34. https://doi.org/10.1007/BF01609863

N. D. Birrell and P. C. W. Davies, *Quantum Fields in Curved Space*, Cambridge University Press,
1982, Section 8.1. https://doi.org/10.1017/CBO9780511622632

A. Fabbri and J. Navarro-Salas, *Modeling Black Hole Evaporation*, Imperial College Press, 2005,
Section 3.2. https://doi.org/10.1142/p378
-/

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace HawkingRadiation

/-! ## A. Damped Hawking Bogoliubov integrals and `ε → 0⁺` limits -/

private lemma norm_sq_Gamma_one_add_mul_I_pos {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 = Real.pi * y / Real.sinh (Real.pi * y) := by
  have hconj : conj (Complex.Gamma (1 + (y : ℂ) * Complex.I)) =
      Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have hnorm : ((‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      Complex.Gamma (1 + (y : ℂ) * Complex.I) * Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective
    (hnorm.trans (Complex.Gamma_one_add_mul_I_mul_Gamma_one_sub_mul_I y hy))

private lemma pi_mul_div_sinh_mul_exp {y : ℝ} (hy : 0 < y) :
    (Real.pi * y / Real.sinh (Real.pi * y)) * Real.exp (Real.pi * y) =
      2 * Real.pi * y / (1 - Real.exp (-(2 * Real.pi * y))) := by
  set z : ℝ := Real.pi * y
  have hz : 0 < z := mul_pos Real.pi_pos hy
  have h2z : 2 * Real.pi * y = 2 * z := by simp [z]; ring
  rw [h2z]
  have hsinh_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hexp_lt : Real.exp (-(2 * z)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 1 - Real.exp (-(2 * z)) ≠ 0 := by linarith
  have hne : Real.exp z - Real.exp (-z) ≠ 0 := by
    have := Real.sinh_eq z; linarith
  have hmul : Real.exp (-(2 * z)) * Real.exp z = Real.exp (-z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq, div_mul_eq_mul_div, div_eq_div_iff (div_ne_zero hne two_ne_zero) hden]
  have : (z * Real.exp z) * (1 - Real.exp (-(2 * z))) =
      z * (Real.exp z - Real.exp (-(2 * z)) * Real.exp z) := by ring
  rw [this, hmul]
  ring

private lemma pi_mul_div_sinh_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    (Real.pi * y / Real.sinh (Real.pi * y)) * Real.exp (-(Real.pi * y)) =
      2 * Real.pi * y / (Real.exp (2 * Real.pi * y) - 1) := by
  set z : ℝ := Real.pi * y
  have hz : 0 < z := mul_pos Real.pi_pos hy
  have h2z : 2 * Real.pi * y = 2 * z := by simp [z]; ring
  rw [h2z]
  have hsinh_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hexp_gt : 1 < Real.exp (2 * z) := Real.one_lt_exp_iff.mpr (by linarith)
  have hden : Real.exp (2 * z) - 1 ≠ 0 := by linarith
  have hne : Real.exp z - Real.exp (-z) ≠ 0 := by
    have := Real.sinh_eq z; linarith
  have hmul : Real.exp (2 * z) * Real.exp (-z) = Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq, div_mul_eq_mul_div, div_eq_div_iff (div_ne_zero hne two_ne_zero) hden]
  have : (z * Real.exp (-z)) * (Real.exp (2 * z) - 1) =
      z * (Real.exp (2 * z) * Real.exp (-z) - Real.exp (-z)) := by ring
  rw [this, hmul]
  ring

/-- Damped Hawking Bogoliubov positive-frequency mode-overlap integral
`∫_{x > 0} (x / A)^{i ω / κ} exp(-(ε + i ω') x) dx` for outgoing frequency `ω`,
incoming frequency `ω'`, surface gravity `κ`, affine horizon scale `A`, and damping `ε`.
Physically meaningful on `ω, ω', κ, A, ε > 0`; totalized on `ℝ` via Mathlib's conventions. -/
@[expose] public noncomputable def alphaIntegral (ω ω' κ A ε : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi 0, ((x / A : ℝ) : ℂ) ^ ((ω / κ : ℝ) * Complex.I) *
    Complex.exp (-(((ε : ℂ) + (ω' : ℂ) * Complex.I) * (x : ℂ)))

/-- Damped Hawking Bogoliubov negative-frequency mode-overlap integral
`∫_{x > 0} (x / A)^{i ω / κ} exp(-(ε - i ω') x) dx` for outgoing frequency `ω`,
incoming frequency `ω'`, surface gravity `κ`, affine horizon scale `A`, and damping `ε`.
Physically meaningful on `ω, ω', κ, A, ε > 0`. -/
@[expose] public noncomputable def betaIntegral (ω ω' κ A ε : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi 0, ((x / A : ℝ) : ℂ) ^ ((ω / κ : ℝ) * Complex.I) *
    Complex.exp (-(((ε : ℂ) - (ω' : ℂ) * Complex.I) * (x : ℂ)))

private lemma hawking_mode_integral_eval {ω κ A : ℝ} (hA : 0 < A) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Ioi 0, ((x / A : ℝ) : ℂ) ^ ((ω / κ : ℝ) * Complex.I) *
        Complex.exp (-(z * (x : ℂ))) =
      (A : ℂ) ^ (-((ω / κ : ℝ) * Complex.I)) *
        (z ^ (-(1 + (ω / κ : ℝ) * Complex.I)) *
          Complex.Gamma (1 + (ω / κ : ℝ) * Complex.I)) := by
  set s : ℂ := (ω / κ : ℝ) * Complex.I
  set a : ℂ := 1 + s
  have ha : 0 < a.re := by simp [a, s]
  have hcongr : EqOn
      (fun x : ℝ => ((x / A : ℝ) : ℂ) ^ s * Complex.exp (-(z * (x : ℂ))))
      (fun x : ℝ => (A : ℂ) ^ (-s) * ((x : ℂ) ^ (a - 1) * Complex.exp (-(z * (x : ℂ)))))
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [mem_Ioi] at hx
    have hdiv : ((x / A : ℝ) : ℂ) ^ s = (A : ℂ) ^ (-s) * (x : ℂ) ^ s := by
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le
        (inv_nonneg.mpr hA.le), Complex.ofReal_inv,
        Complex.inv_cpow_ofReal_nonneg hA.le s, ← Complex.cpow_neg, mul_comm]
    have has : a - 1 = s := by simp [a]
    rw [hdiv, has, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos ha hz]

/-- **Closed-form evaluation of the damped Hawking α-integral.**

For `A > 0` and `ε > 0`,
`alphaIntegral ω ω' κ A ε = A^{-i ω / κ} (ε + i ω')^{-(1 + i ω / κ)} Γ(1 + i ω / κ)`. -/
public theorem alphaIntegral_eq {ω ω' κ A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    alphaIntegral ω ω' κ A ε =
      (A : ℂ) ^ (-((ω / κ : ℝ) * Complex.I)) *
        (((ε : ℂ) + (ω' : ℂ) * Complex.I) ^ (-(1 + (ω / κ : ℝ) * Complex.I)) *
          Complex.Gamma (1 + (ω / κ : ℝ) * Complex.I)) :=
  hawking_mode_integral_eval hA (by simpa using hε)

/-- **Closed-form evaluation of the damped Hawking β-integral.**

For `A > 0` and `ε > 0`,
`betaIntegral ω ω' κ A ε = A^{-i ω / κ} (ε - i ω')^{-(1 + i ω / κ)} Γ(1 + i ω / κ)`. -/
public theorem betaIntegral_eq {ω ω' κ A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    betaIntegral ω ω' κ A ε =
      (A : ℂ) ^ (-((ω / κ : ℝ) * Complex.I)) *
        (((ε : ℂ) - (ω' : ℂ) * Complex.I) ^ (-(1 + (ω / κ : ℝ) * Complex.I)) *
          Complex.Gamma (1 + (ω / κ : ℝ) * Complex.I)) :=
  hawking_mode_integral_eval hA (by simpa using hε)

private lemma arg_of_re_pos {ε ω' : ℝ} (hε : 0 < ε) :
    Complex.arg ((ε : ℂ) + (ω' : ℂ) * Complex.I) = Real.arctan (ω' / ε) := by
  set z : ℂ := (ε : ℂ) + (ω' : ℂ) * Complex.I
  have hre : 0 < z.re := by simp [z, hε]
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg z) = ω' / ε := by
    rw [Complex.tan_arg]; simp [z]
  rw [← htan, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

private lemma norm_sq_add_mul_I (ε ω' : ℝ) :
    ‖(ε : ℂ) + (ω' : ℂ) * Complex.I‖ ^ 2 = ε ^ 2 + ω' ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma norm_sq_hawking_factor {y ε ω' : ℝ} (hε : 0 < ε) :
    ‖((ε : ℂ) + (ω' : ℂ) * Complex.I) ^ (-(1 + (y : ℂ) * Complex.I))‖ ^ 2 =
      (ε ^ 2 + ω' ^ 2)⁻¹ * Real.exp (2 * y * Real.arctan (ω' / ε)) := by
  set z : ℂ := (ε : ℂ) + (ω' : ℂ) * Complex.I
  have hz0 : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [z] at hre
    linarith
  have hnorm := Complex.norm_cpow_of_ne_zero hz0 (-(1 + (y : ℂ) * Complex.I))
  have hwre : (-(1 + (y : ℂ) * Complex.I)).re = -1 := by simp
  have hwim : (-(1 + (y : ℂ) * Complex.I)).im = -y := by simp
  rw [hwre, hwim, arg_of_re_pos hε] at hnorm
  have hnr : ‖z‖ ^ (-1 : ℝ) = ‖z‖⁻¹ := Real.rpow_neg_one ‖z‖
  rw [hnorm, hnr, div_eq_mul_inv, ← Real.exp_neg, mul_pow, inv_pow, norm_sq_add_mul_I,
    ← Real.exp_nat_mul]
  congr 1
  congr 1
  ring

/-- **Exact squared modulus of the damped α-integral.**

For `ω > 0`, `κ > 0`, `A > 0`, and `ε > 0`, `‖alphaIntegral ω ω' κ A ε‖²` equals
`(ε² + ω'²)⁻¹ exp((2 ω / κ) arctan(ω' / ε)) · (π (ω / κ) / sinh(π ω / κ))`.
The affine horizon scale `A > 0` drops out as a pure phase. -/
public lemma norm_sq_alphaIntegral {ω ω' κ A ε : ℝ} (hω : 0 < ω) (hκ : 0 < κ)
    (hA : 0 < A) (hε : 0 < ε) :
    ‖alphaIntegral ω ω' κ A ε‖ ^ 2 =
      (ε ^ 2 + ω' ^ 2)⁻¹ * Real.exp (2 * (ω / κ) * Real.arctan (ω' / ε)) *
        (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) := by
  rw [alphaIntegral_eq hA hε, norm_mul, norm_mul, mul_pow, mul_pow]
  have hA1 : ‖(A : ℂ) ^ (-((ω / κ : ℝ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]
    simp
  rw [hA1, one_pow, one_mul, norm_sq_hawking_factor hε,
    norm_sq_Gamma_one_add_mul_I_pos (div_pos hω hκ)]

/-- **Exact squared modulus of the damped β-integral.**

For `ω > 0`, `κ > 0`, `A > 0`, and `ε > 0`, `‖betaIntegral ω ω' κ A ε‖²` equals
`(ε² + ω'²)⁻¹ exp(-(2 ω / κ) arctan(ω' / ε)) · (π (ω / κ) / sinh(π ω / κ))`. -/
public lemma norm_sq_betaIntegral {ω ω' κ A ε : ℝ} (hω : 0 < ω) (hκ : 0 < κ)
    (hA : 0 < A) (hε : 0 < ε) :
    ‖betaIntegral ω ω' κ A ε‖ ^ 2 =
      (ε ^ 2 + ω' ^ 2)⁻¹ * Real.exp (-(2 * (ω / κ) * Real.arctan (ω' / ε))) *
        (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) := by
  rw [betaIntegral_eq hA hε, norm_mul, norm_mul, mul_pow, mul_pow]
  have hA1 : ‖(A : ℂ) ^ (-((ω / κ : ℝ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]
    simp
  have hsub : (ε : ℂ) - (ω' : ℂ) * Complex.I = (ε : ℂ) + ((-ω' : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hA1, one_pow, one_mul, hsub, norm_sq_hawking_factor hε,
    norm_sq_Gamma_one_add_mul_I_pos (div_pos hω hκ), neg_div, Real.arctan_neg]
  congr 1
  congr 1
  · ring
  · congr 1; ring

/-- **Exact damped Bogoliubov ratio.**

For `ω > 0`, `κ > 0`, `A > 0`, and `ε > 0`,
`‖betaIntegral ω ω' κ A ε‖² / ‖alphaIntegral ω ω' κ A ε‖² = exp(-(4 ω / κ) arctan(ω' / ε))`. -/
public lemma norm_sq_betaIntegral_div_alphaIntegral {ω ω' κ A ε : ℝ}
    (hω : 0 < ω) (hκ : 0 < κ) (hA : 0 < A) (hε : 0 < ε) :
    ‖betaIntegral ω ω' κ A ε‖ ^ 2 / ‖alphaIntegral ω ω' κ A ε‖ ^ 2 =
      Real.exp (-(4 * (ω / κ) * Real.arctan (ω' / ε))) := by
  rw [norm_sq_betaIntegral hω hκ hA hε, norm_sq_alphaIntegral hω hκ hA hε]
  have hden : ε ^ 2 + ω' ^ 2 ≠ 0 := by positivity
  have hGpos : 0 < Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ)) := by
    have hy : 0 < Real.pi * (ω / κ) := mul_pos Real.pi_pos (div_pos hω hκ)
    exact div_pos hy (Real.sinh_pos_iff.mpr hy)
  rw [mul_div_mul_right _ _ hGpos.ne', mul_div_mul_left _ _ (inv_ne_zero hden), ← Real.exp_sub]
  congr 1; ring

private lemma tendsto_arctan_div_nhdsGT {ω' : ℝ} (hω' : 0 < ω') :
    Tendsto (fun ε : ℝ => Real.arctan (ω' / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hdiv : Tendsto (fun ε : ℝ => ω' / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := ω')).pos_mul_atTop hω' tendsto_inv_nhdsGT_zero
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv

/-- **Exact `ε → 0⁺` limit of the squared α-integral.**

For `ω > 0`, `ω' > 0`, `κ > 0`, and `A > 0`,
`‖alphaIntegral ω ω' κ A ε‖² → 2 π (ω / κ) / (ω'² (1 - exp(-2 π ω / κ)))` as `ε → 0⁺`. -/
public lemma tendsto_norm_sq_alphaIntegral {ω ω' κ A : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) (hA : 0 < A) :
    Tendsto (fun ε : ℝ => ‖alphaIntegral ω ω' κ A ε‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (ω / κ) / (ω' ^ 2 * (1 - Real.exp (-(2 * Real.pi * ω / κ)))))) := by
  have hinv : Tendsto (fun ε : ℝ => (ε ^ 2 + ω' ^ 2)⁻¹) (𝓝[>] 0) (𝓝 (ω' ^ 2)⁻¹) := by
    have h0 : Tendsto (fun ε : ℝ => ε ^ 2 + ω' ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2 + ω' ^ 2)) :=
      ((continuous_id.pow 2).add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h0.inv₀ (by positivity)
  have hexp : Tendsto (fun ε : ℝ => Real.exp (2 * (ω / κ) * Real.arctan (ω' / ε)))
      (𝓝[>] 0) (𝓝 (Real.exp (Real.pi * (ω / κ)))) := by
    have h1 := (Real.continuous_exp.tendsto _).comp
      ((tendsto_arctan_div_nhdsGT hω').const_mul (2 * (ω / κ)))
    have harg : 2 * (ω / κ) * (Real.pi / 2) = Real.pi * (ω / κ) := by ring
    simpa only [Function.comp_def, harg] using h1
  have hprod := (hinv.mul hexp).mul_const (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ)))
  have hlim : (ω' ^ 2)⁻¹ * Real.exp (Real.pi * (ω / κ)) *
      (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) =
      2 * Real.pi * (ω / κ) / (ω' ^ 2 * (1 - Real.exp (-(2 * Real.pi * ω / κ)))) := by
    have hsh := pi_mul_div_sinh_mul_exp (div_pos hω hκ)
    calc
      (ω' ^ 2)⁻¹ * Real.exp (Real.pi * (ω / κ)) *
          (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ)))
          = (ω' ^ 2)⁻¹ * ((Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) *
              Real.exp (Real.pi * (ω / κ))) := by ring
      _ = (ω' ^ 2)⁻¹ * (2 * Real.pi * (ω / κ) / (1 - Real.exp (-(2 * Real.pi * (ω / κ))))) := by
          rw [hsh]
      _ = 2 * Real.pi * (ω / κ) / (ω' ^ 2 * (1 - Real.exp (-(2 * Real.pi * ω / κ)))) := by
          rw [show 2 * Real.pi * (ω / κ) = 2 * Real.pi * ω / κ by ring]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (norm_sq_alphaIntegral hω hκ hA hε).symm

/-- **Exact `ε → 0⁺` limit of the squared β-integral.**

For `ω > 0`, `ω' > 0`, `κ > 0`, and `A > 0`,
`‖betaIntegral ω ω' κ A ε‖² → 2 π (ω / κ) / (ω'² (exp(2 π ω / κ) - 1))` as `ε → 0⁺`. -/
public lemma tendsto_norm_sq_betaIntegral {ω ω' κ A : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) (hA : 0 < A) :
    Tendsto (fun ε : ℝ => ‖betaIntegral ω ω' κ A ε‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (ω / κ) / (ω' ^ 2 * (Real.exp (2 * Real.pi * ω / κ) - 1)))) := by
  have hinv : Tendsto (fun ε : ℝ => (ε ^ 2 + ω' ^ 2)⁻¹) (𝓝[>] 0) (𝓝 (ω' ^ 2)⁻¹) := by
    have h0 : Tendsto (fun ε : ℝ => ε ^ 2 + ω' ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2 + ω' ^ 2)) :=
      ((continuous_id.pow 2).add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h0.inv₀ (by positivity)
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(2 * (ω / κ) * Real.arctan (ω' / ε))))
      (𝓝[>] 0) (𝓝 (Real.exp (-(Real.pi * (ω / κ))))) := by
    have h1 := (Real.continuous_exp.tendsto _).comp
      (((tendsto_arctan_div_nhdsGT hω').const_mul (2 * (ω / κ))).neg)
    have harg : -(2 * (ω / κ) * (Real.pi / 2)) = -(Real.pi * (ω / κ)) := by ring
    simpa only [Function.comp_def, harg] using h1
  have hprod := (hinv.mul hexp).mul_const (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ)))
  have hlim : (ω' ^ 2)⁻¹ * Real.exp (-(Real.pi * (ω / κ))) *
      (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) =
      2 * Real.pi * (ω / κ) / (ω' ^ 2 * (Real.exp (2 * Real.pi * ω / κ) - 1)) := by
    have hsh := pi_mul_div_sinh_mul_exp_neg (div_pos hω hκ)
    calc
      (ω' ^ 2)⁻¹ * Real.exp (-(Real.pi * (ω / κ))) *
          (Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ)))
          = (ω' ^ 2)⁻¹ * ((Real.pi * (ω / κ) / Real.sinh (Real.pi * (ω / κ))) *
              Real.exp (-(Real.pi * (ω / κ)))) := by ring
      _ = (ω' ^ 2)⁻¹ * (2 * Real.pi * (ω / κ) / (Real.exp (2 * Real.pi * (ω / κ)) - 1)) := by
          rw [hsh]
      _ = 2 * Real.pi * (ω / κ) / (ω' ^ 2 * (Real.exp (2 * Real.pi * ω / κ) - 1)) := by
          rw [show 2 * Real.pi * (ω / κ) = 2 * Real.pi * ω / κ by ring]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (norm_sq_betaIntegral hω hκ hA hε).symm

/-- **Hawking Boltzmann ratio for damped Bogoliubov overlap integrals.**

For every outgoing frequency `ω > 0`, incoming frequency `ω' > 0`, surface gravity `κ > 0`,
and affine scale `A > 0`, the ratio `‖betaIntegral ω ω' κ A ε‖² / ‖alphaIntegral ω ω' κ A ε‖²`
tends to `exp(-2 π ω / κ)` as `ε → 0⁺`, independent of incoming frequency `ω'` and scale `A`.

Source: S. W. Hawking, "Particle creation by black holes", *Commun. Math. Phys.* 43 (1975),
§2. https://doi.org/10.1007/BF02345020 -/
public theorem tendsto_bogoliubov_boltzmann_ratio {ω ω' κ A : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) (hA : 0 < A) :
    Tendsto (fun ε : ℝ => ‖betaIntegral ω ω' κ A ε‖ ^ 2 / ‖alphaIntegral ω ω' κ A ε‖ ^ 2)
      (𝓝[>] 0) (𝓝 (Real.exp (-(2 * Real.pi * ω / κ)))) := by
  have h1 : Tendsto (fun ε : ℝ => Real.exp (-(4 * (ω / κ) * Real.arctan (ω' / ε))))
      (𝓝[>] 0) (𝓝 (Real.exp (-(2 * Real.pi * ω / κ)))) := by
    have h0 := (Real.continuous_exp.tendsto _).comp
      (((tendsto_arctan_div_nhdsGT hω').const_mul (4 * (ω / κ))).neg)
    have harg : -(4 * (ω / κ) * (Real.pi / 2)) = -(2 * Real.pi * ω / κ) := by ring
    simpa only [Function.comp_def, harg] using h0
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (norm_sq_betaIntegral_div_alphaIntegral hω hκ hA hε).symm

/-! ## B. Klein–Gordon spectral densities, finite-band integrals, and the Planck spectrum -/

/-- Klein–Gordon normalized positive-frequency Bogoliubov spectral density
`|α_{ω ω'}|² = (2 π κ ω')⁻¹ (1 - exp(-2 π ω / κ))⁻¹` for outgoing frequency `ω > 0`,
incoming frequency `ω' > 0`, and surface gravity `κ > 0`. -/
@[expose] public noncomputable def alphaDensity (ω ω' κ : ℝ) : ℝ :=
  (2 * Real.pi * κ * ω')⁻¹ * (1 - Real.exp (-(2 * Real.pi * ω / κ)))⁻¹

/-- Klein–Gordon normalized negative-frequency Bogoliubov spectral density
`|β_{ω ω'}|² = (2 π κ ω')⁻¹ (exp(2 π ω / κ) - 1)⁻¹` for outgoing frequency `ω > 0`,
incoming frequency `ω' > 0`, and surface gravity `κ > 0`. -/
@[expose] public noncomputable def betaDensity (ω ω' κ : ℝ) : ℝ :=
  (2 * Real.pi * κ * ω')⁻¹ * (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹

/-- The Klein–Gordon normalized damped α-overlap `(ω' / (4 π² ω)) ‖alphaIntegral‖²`
converges to `alphaDensity ω ω' κ` as `ε → 0⁺`. -/
public lemma tendsto_alphaDensity {ω ω' κ A : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) (hA : 0 < A) :
    Tendsto (fun ε : ℝ => (ω' / (4 * Real.pi ^ 2 * ω)) * ‖alphaIntegral ω ω' κ A ε‖ ^ 2)
      (𝓝[>] 0) (𝓝 (alphaDensity ω ω' κ)) := by
  have h := (tendsto_norm_sq_alphaIntegral hω hω' hκ hA).const_mul (ω' / (4 * Real.pi ^ 2 * ω))
  have heq : (ω' / (4 * Real.pi ^ 2 * ω)) *
      (2 * Real.pi * (ω / κ) / (ω' ^ 2 * (1 - Real.exp (-(2 * Real.pi * ω / κ))))) =
      alphaDensity ω ω' κ := by
    unfold alphaDensity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : 1 - Real.exp (-(2 * Real.pi * ω / κ)) ≠ 0 := by
      have : Real.exp (-(2 * Real.pi * ω / κ)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      linarith
    field_simp [hω.ne', hω'.ne', hκ.ne', hpi, hden]
    ring
  rwa [heq] at h

/-- The Klein–Gordon normalized damped β-overlap `(ω' / (4 π² ω)) ‖betaIntegral‖²`
converges to `betaDensity ω ω' κ` as `ε → 0⁺`. -/
public lemma tendsto_betaDensity {ω ω' κ A : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) (hA : 0 < A) :
    Tendsto (fun ε : ℝ => (ω' / (4 * Real.pi ^ 2 * ω)) * ‖betaIntegral ω ω' κ A ε‖ ^ 2)
      (𝓝[>] 0) (𝓝 (betaDensity ω ω' κ)) := by
  have h := (tendsto_norm_sq_betaIntegral hω hω' hκ hA).const_mul (ω' / (4 * Real.pi ^ 2 * ω))
  have heq : (ω' / (4 * Real.pi ^ 2 * ω)) *
      (2 * Real.pi * (ω / κ) / (ω' ^ 2 * (Real.exp (2 * Real.pi * ω / κ) - 1))) =
      betaDensity ω ω' κ := by
    unfold betaDensity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : Real.exp (2 * Real.pi * ω / κ) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * Real.pi * ω / κ) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    field_simp [hω.ne', hω'.ne', hκ.ne', hpi, hden]
    ring
  rwa [heq] at h

/-- **Klein–Gordon Bogoliubov density identities.**

For `ω > 0`, `ω' > 0`, and `κ > 0`:
1. `0 < betaDensity ω ω' κ` (nonzero negative-frequency spectral density),
2. `alphaDensity ω ω' κ - betaDensity ω ω' κ = (2 π κ ω')⁻¹`,
3. `betaDensity ω ω' κ / alphaDensity ω ω' κ = exp(-2 π ω / κ)`. -/
public theorem bogoliubov_density_identities {ω ω' κ : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hκ : 0 < κ) :
    0 < betaDensity ω ω' κ ∧
      alphaDensity ω ω' κ - betaDensity ω ω' κ = (2 * Real.pi * κ * ω')⁻¹ ∧
      betaDensity ω ω' κ / alphaDensity ω ω' κ = Real.exp (-(2 * Real.pi * ω / κ)) := by
  set x : ℝ := 2 * Real.pi * ω / κ
  have hx : 0 < x := by positivity
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos1 : 0 < Real.exp x - 1 := by linarith
  have hpos2 : 0 < 1 - Real.exp (-x) := by linarith
  have hpref : 0 < (2 * Real.pi * κ * ω')⁻¹ := by positivity
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨mul_pos hpref (inv_pos.mpr hpos1), ?_, ?_⟩
  · unfold alphaDensity betaDensity
    change (2 * Real.pi * κ * ω')⁻¹ * (1 - Real.exp (-x))⁻¹ -
      (2 * Real.pi * κ * ω')⁻¹ * (Real.exp x - 1)⁻¹ = (2 * Real.pi * κ * ω')⁻¹
    rw [← mul_sub]
    suffices h : (1 - Real.exp (-x))⁻¹ - (Real.exp x - 1)⁻¹ = 1 by rw [h, mul_one]
    field_simp [hpos1.ne', hpos2.ne']
    nlinarith [hmul]
  · unfold alphaDensity betaDensity
    change ((2 * Real.pi * κ * ω')⁻¹ * (Real.exp x - 1)⁻¹) /
      ((2 * Real.pi * κ * ω')⁻¹ * (1 - Real.exp (-x))⁻¹) = Real.exp (-x)
    rw [mul_div_mul_left _ _ hpref.ne']
    field_simp [hpos1.ne', hpos2.ne']
    nlinarith [hmul]

/-- **Finite-band integral identity for `alphaDensity` and `betaDensity`.**

For `ω > 0`, `κ > 0`, `W > 0`, and `a > 0`, setting `b = a exp(2 π κ W)` (so that
`W = log(b / a) / (2 π κ)` is the scaled logarithmic bandwidth of `[a, b]`), the `ω'`-integrals
of `alphaDensity ω ω' κ` and `betaDensity ω ω' κ` over `[a, b]` equal
`W / (1 - exp(-2 π ω / κ))` and `W / (exp(2 π ω / κ) - 1) > 0`, with difference `W` and ratio
`exp(-2 π ω / κ)`. -/
public lemma integral_alphaDensity_betaDensity_band {ω κ W a : ℝ}
    (hω : 0 < ω) (hκ : 0 < κ) (hW : 0 < W) (ha : 0 < a) :
    let b : ℝ := a * Real.exp (2 * Real.pi * κ * W)
    let Aint : ℝ := ∫ ω' in a..b, alphaDensity ω ω' κ
    let Bint : ℝ := ∫ ω' in a..b, betaDensity ω ω' κ
    Aint = W / (1 - Real.exp (-(2 * Real.pi * ω / κ))) ∧
      Bint = W / (Real.exp (2 * Real.pi * ω / κ) - 1) ∧
      Aint - Bint = W ∧
      Bint / Aint = Real.exp (-(2 * Real.pi * ω / κ)) ∧
      0 < Bint := by
  dsimp only
  set b : ℝ := a * Real.exp (2 * Real.pi * κ * W)
  have hb : 0 < b := mul_pos ha (Real.exp_pos _)
  have hlog : Real.log (b / a) = 2 * Real.pi * κ * W := by
    rw [show b / a = Real.exp (2 * Real.pi * κ * W) by unfold b; field_simp [ha.ne'],
      Real.log_exp]
  have hinv_int : ∫ ω' in a..b, ω'⁻¹ = 2 * Real.pi * κ * W := by
    rw [integral_inv_of_pos ha hb, hlog]
  have hA : ∫ ω' in a..b, alphaDensity ω ω' κ =
      W / (1 - Real.exp (-(2 * Real.pi * ω / κ))) := by
    have hcongr : (fun ω' : ℝ => alphaDensity ω ω' κ) =
        fun ω' : ℝ => ((2 * Real.pi * κ)⁻¹ * (1 - Real.exp (-(2 * Real.pi * ω / κ)))⁻¹) * ω'⁻¹ := by
      funext ω'
      unfold alphaDensity
      rw [mul_inv]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, hinv_int]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hκ.ne']
  have hB : ∫ ω' in a..b, betaDensity ω ω' κ =
      W / (Real.exp (2 * Real.pi * ω / κ) - 1) := by
    have hcongr : (fun ω' : ℝ => betaDensity ω ω' κ) =
        fun ω' : ℝ => ((2 * Real.pi * κ)⁻¹ * (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹) * ω'⁻¹ := by
      funext ω'
      unfold betaDensity
      rw [mul_inv]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, hinv_int]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hκ.ne']
  set x : ℝ := 2 * Real.pi * ω / κ
  have hx : 0 < x := by positivity
  have hpos1 : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hpos2 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · rw [hA, hB]
    field_simp [hpos1.ne', hpos2.ne']
    nlinarith [hmul]
  · rw [hA, hB]
    field_simp [hW.ne', hpos1.ne', hpos2.ne']
    nlinarith [hmul]
  · rw [hB]
    exact div_pos hW hpos1

/-- **Planck / Bose–Einstein occupation weight from Bogoliubov balance and Boltzmann ratio.**

For positive frequency `ω > 0`, surface gravity `κ > 0`, positive algebraic weight `Γ > 0`
(in physical greybody scattering, a transmission probability `0 < Γ ≤ 1`, with `Γ = 1` for
zero backscattering), and scalars `α, β : ℂ` satisfying `‖α‖² - ‖β‖² = Γ` and
`‖β‖² = exp(-2 π ω / κ) ‖α‖²`, the negative-frequency weight satisfies
`‖β‖² = Γ / (exp(2 π ω / κ) - 1) > 0`.

Source: S. W. Hawking, "Particle creation by black holes", *Commun. Math. Phys.* 43 (1975),
§2. https://doi.org/10.1007/BF02345020 -/
public theorem bogoliubov_planck_spectrum {ω κ Γ : ℝ} {α β : ℂ}
    (hω : 0 < ω) (hκ : 0 < κ) (hΓ : 0 < Γ)
    (hunit : ‖α‖ ^ 2 - ‖β‖ ^ 2 = Γ)
    (hratio : ‖β‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) * ‖α‖ ^ 2) :
    ‖β‖ ^ 2 = Γ / (Real.exp (2 * Real.pi * ω / κ) - 1) ∧ 0 < ‖β‖ ^ 2 := by
  set x : ℝ := 2 * Real.pi * ω / κ
  have hx : 0 < x := by positivity
  have hden : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hα : ‖α‖ ^ 2 = Real.exp x * ‖β‖ ^ 2 := by
    calc
      ‖α‖ ^ 2 = 1 * ‖α‖ ^ 2 := (one_mul _).symm
      _ = (Real.exp x * Real.exp (-x)) * ‖α‖ ^ 2 := by rw [hmul]
      _ = Real.exp x * (Real.exp (-x) * ‖α‖ ^ 2) := by ring
      _ = Real.exp x * ‖β‖ ^ 2 := by rw [← hratio]
  have hbal : (Real.exp x - 1) * ‖β‖ ^ 2 = Γ := by linarith
  have hval : ‖β‖ ^ 2 = Γ / (Real.exp x - 1) := by
    rw [eq_div_iff hden.ne']
    linarith
  exact ⟨hval, hval ▸ div_pos hΓ hden⟩

end HawkingRadiation
