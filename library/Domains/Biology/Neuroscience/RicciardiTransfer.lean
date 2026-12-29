/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ricciardi transfer function of a leaky integrate-and-fire population

`Domains.Biology.Neuroscience.RicciardiTransfer.LIFNeuron` bundles the parameters of a leaky
integrate-and-fire neuron, and `Domains.Biology.Neuroscience.RicciardiTransfer.transferFunction`
is the Ricciardi transfer function `φ(μ, σ)` of a population of such neurons receiving input of
mean `μ` and noise intensity `σ > 0`. For every neuron and every input, `transferFunction_pos`
gives `0 < φ(μ, σ)` and `transferFunction_le_inv_tref` gives `φ(μ, σ) ≤ 1 / t_ref` when
`t_ref > 0`; `strictMono_transferFunction` shows that `φ(μ, σ)` is strictly increasing in `μ` for
every fixed `σ > 0`. For every real `q`, `integral_stationaryProfile` shows that the stationary
profile `p(v) = (2 q τ / σ) e^{-x²} ∫_x^y H(u - r) e^{u²} du` of the Fokker–Planck description, with
`x = (v - V_L - μ) / σ`, `y = (θ - V_L - μ) / σ`, `r = (V_r - V_L - μ) / σ` and `H` the Heaviside
step with `H(0) = 1`, is integrable on `(-∞, θ)` with integral
`q τ √π ∫_r^y e^{u²} (1 + erf u) du`.

For a network of populations, `IsSelfConsistent` is the system of self-consistency equations
`Q_i = φ(μ_i(Q), σ_i(Q))` and `relaxationField` is the right-hand side of the relaxation dynamics
`τ_i dQ_i/dt = -Q_i + φ(μ_i(Q), σ_i(Q))` with time constants `τ_i > 0`. For such time constants,
`isSelfConsistent_iff_relaxationField_eq_zero` and `isSelfConsistent_iff_hasDerivAt_const` show
that the self-consistent rate vectors are exactly the zeros of that right-hand side, equivalently
the vectors at which the constant path solves the dynamics.
-/

public section

namespace Domains.Biology.Neuroscience.RicciardiTransfer

open MeasureTheory Real ProbabilityTheory Set
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio inverseMillsRatio_pos
  strictAnti_inverseMillsRatio)

/-- **Leaky integrate-and-fire neuron.** The parameters of a leaky integrate-and-fire neuron: a
time constant $\tau > 0$, a leak potential $V_L$, a threshold $\theta$, a reset potential
$V_r < \theta$ and a refractory period $t_{\mathrm{ref}} \ge 0$. Bundling these five parameters
and their constraints into one type is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`fokker-planck-population-density-of-integrate-and-fire-neurons/`
`ricciardi-transfer-function-and-self-consistent-population-rates.md`,
which credits [G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, *The dynamic
brain: from spiking neurons to neural masses and cortical fields* (section "The mean-field model"
(Equations 29–33))][deco2008dynamic] (not read; unverified) and [N. Brunel and V. Hakim, *Fast
global oscillations in networks of integrate-and-fire neurons with low firing
rates*][brunel1999fast] (not read; unverified). -/
structure LIFNeuron where
  τ : ℝ
  VL : ℝ
  θ : ℝ
  Vr : ℝ
  tref : ℝ
  τ_pos : 0 < τ
  Vr_lt_θ : Vr < θ
  tref_nonneg : 0 ≤ tref

-- The fields are introduced by the docstring of `LIFNeuron`.
attribute [nolint docBlame] LIFNeuron.τ LIFNeuron.VL LIFNeuron.θ LIFNeuron.Vr LIFNeuron.tref
  LIFNeuron.τ_pos LIFNeuron.Vr_lt_θ LIFNeuron.tref_nonneg

/-- **Ricciardi transfer function.** For a leaky integrate-and-fire neuron with time constant
$\tau > 0$, leak potential $V_L$, threshold $\theta$, reset potential $V_r < \theta$ and refractory
period $t_{\mathrm{ref}} \ge 0$, and for input of mean $\mu$ and noise intensity $\sigma > 0$, the
transfer function is

$$
\phi(\mu, \sigma) = \Big[t_{\mathrm{ref}} + \tau \sqrt{\pi}
\int_{(V_r - V_L - \mu)/\sigma}^{(\theta - V_L - \mu)/\sigma}
e^{u^2} \big(1 + \operatorname{erf}(u)\big)\, du\Big]^{-1},
$$

where $\operatorname{erf}(u) = \frac{2}{\sqrt{\pi}} \int_0^u e^{-s^2}\, ds$ is the error function.
The noise intensity $\sigma$ is positive by its type.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`fokker-planck-population-density-of-integrate-and-fire-neurons/`
`ricciardi-transfer-function-and-self-consistent-population-rates.md`,
which credits [G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, *The dynamic
brain: from spiking neurons to neural masses and cortical fields* (section "The mean-field model"
(Equations 29–33))][deco2008dynamic] (not read; unverified) and [N. Brunel and V. Hakim, *Fast
global oscillations in networks of integrate-and-fire neurons with low firing
rates*][brunel1999fast] (not read; unverified). -/
noncomputable def transferFunction (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) : ℝ :=
  (n.tref + n.τ * √π * ∫ u in (n.Vr - n.VL - μ) / σ..(n.θ - n.VL - μ) / σ,
    rexp (u ^ 2) * (1 + erf u))⁻¹

theorem transferFunction_eq (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    transferFunction n μ σ = (n.tref + n.τ * √π *
      ∫ u in (n.Vr - n.VL - μ) / σ..(n.θ - n.VL - μ) / σ, rexp (u ^ 2) * (1 + erf u))⁻¹ := by
  rw [transferFunction]

theorem inv_transferFunction (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    (transferFunction n μ σ)⁻¹ = n.tref + n.τ * √π *
      ∫ u in (n.Vr - n.VL - μ) / σ..(n.θ - n.VL - μ) / σ, rexp (u ^ 2) * (1 + erf u) := by
  rw [transferFunction_eq, inv_inv]

private theorem integrand_pos (u : ℝ) : 0 < rexp (u ^ 2) * (1 + erf u) := by
  have h1 : -1 ≤ erf (u - 1) := (erf_mem_Icc _).1
  have h2 : erf (u - 1) < erf u := strictMono_erf (by linarith)
  exact mul_pos (exp_pos _) (by linarith)

private theorem continuous_erf : Continuous erf := by
  have hc : Continuous fun t : ℝ => rexp (-t ^ 2) := by fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)

private theorem continuous_integrand : Continuous fun u : ℝ => rexp (u ^ 2) * (1 + erf u) := by
  have := continuous_erf
  fun_prop

-- The integrand is `2 / √(2π)` times the reciprocal of the inverse Mills ratio at `√2 u`.
private theorem integrand_eq (u : ℝ) :
    rexp (u ^ 2) * (1 + erf u) = 2 / √(2 * π) * (inverseMillsRatio (√2 * u))⁻¹ := by
  have hΦ : cdf (gaussianReal 0 1) (√2 * u) ≠ 0 := by
    intro h
    have hpos := inverseMillsRatio_pos (√2 * u)
    rw [inverseMillsRatio, h, div_zero] at hpos
    exact lt_irrefl 0 hpos
  have he : -(√2 * u - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -u ^ 2 := by
    rw [sub_zero, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), NNReal.coe_one]
    ring
  rw [erf_eq_two_mul_cdf_sub_one, inverseMillsRatio, gaussianPDFReal, he, NNReal.coe_one,
    mul_one, exp_neg]
  have h2π : √(2 * π) ≠ 0 := by positivity
  field_simp
  ring

private theorem strictMono_integrand :
    StrictMono fun u : ℝ => rexp (u ^ 2) * (1 + erf u) := by
  intro u w huw
  simp only [integrand_eq]
  have hu := inverseMillsRatio_pos (√2 * u)
  have hw := inverseMillsRatio_pos (√2 * w)
  have hlt : inverseMillsRatio (√2 * w) < inverseMillsRatio (√2 * u) :=
    strictAnti_inverseMillsRatio (mul_lt_mul_of_pos_left huw (by positivity))
  exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hu hw).2 hlt) (by positivity)

private theorem lower_lt_upper (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    (n.Vr - n.VL - μ) / σ < (n.θ - n.VL - μ) / σ :=
  (div_lt_div_iff_of_pos_right σ.2).2 (by linarith [n.Vr_lt_θ])

private theorem integral_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ u in a..b, rexp (u ^ 2) * (1 + erf u) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_integrand.intervalIntegrable _ _)
    (fun u _ => integrand_pos u) hab

private theorem integral_lt_integral_add {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    (∫ u in a..b, rexp (u ^ 2) * (1 + erf u)) <
      ∫ u in a + δ..b + δ, rexp (u ^ 2) * (1 + erf u) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => rexp (u ^ 2) * (1 + erf u)) δ (a := a) (b := b)
  rw [← hshift]
  have hc := continuous_integrand
  have hcδ : Continuous fun u : ℝ => rexp ((u + δ) ^ 2) * (1 + erf (u + δ)) :=
    hc.comp (continuous_id.add continuous_const)
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hcδ.sub hc).intervalIntegrable a b)
    (fun u _ => sub_pos.2 (strictMono_integrand (lt_add_of_pos_right u hδ))) hab
  simp only [Pi.sub_apply] at hpos
  rw [intervalIntegral.integral_sub (hcδ.intervalIntegrable a b) (hc.intervalIntegrable a b)]
    at hpos
  linarith

private theorem denom_pos (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    0 < n.τ * √π * ∫ u in (n.Vr - n.VL - μ) / σ..(n.θ - n.VL - μ) / σ,
      rexp (u ^ 2) * (1 + erf u) :=
  mul_pos (mul_pos n.τ_pos (sqrt_pos.2 pi_pos)) (integral_pos (lower_lt_upper n μ σ))

theorem transferFunction_pos (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) :
    0 < transferFunction n μ σ := by
  rw [transferFunction_eq]
  exact inv_pos.2 (add_pos_of_nonneg_of_pos n.tref_nonneg (denom_pos n μ σ))

theorem transferFunction_le_inv_tref (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ})
    (h : 0 < n.tref) : transferFunction n μ σ ≤ n.tref⁻¹ := by
  rw [transferFunction_eq]
  exact inv_anti₀ h (le_add_of_nonneg_right (denom_pos n μ σ).le)

theorem strictMono_transferFunction (n : LIFNeuron) (σ : {σ : ℝ // 0 < σ}) :
    StrictMono fun μ => transferFunction n μ σ := by
  intro μ₁ μ₂ hμ
  simp only [transferFunction_eq]
  refine inv_strictAnti₀ (add_pos_of_nonneg_of_pos n.tref_nonneg (denom_pos n μ₂ σ)) ?_
  have hδ : 0 < (μ₂ - μ₁) / σ := div_pos (sub_pos.2 hμ) σ.2
  have ha : (n.Vr - n.VL - μ₁) / σ = (n.Vr - n.VL - μ₂) / σ + (μ₂ - μ₁) / σ := by
    rw [← add_div]
    congr 1
    ring
  have hb : (n.θ - n.VL - μ₁) / σ = (n.θ - n.VL - μ₂) / σ + (μ₂ - μ₁) / σ := by
    rw [← add_div]
    congr 1
    ring
  rw [ha, hb]
  have hlt := integral_lt_integral_add (lower_lt_upper n μ₂ σ) hδ
  have hc : 0 < n.τ * √π := mul_pos n.τ_pos (sqrt_pos.2 pi_pos)
  exact (add_lt_add_iff_left n.tref).2 (mul_lt_mul_of_pos_left hlt hc)

private theorem integral_Iic_exp_neg_sq (r : ℝ) :
    ∫ x in Iic r, rexp (-x ^ 2) = √π / 2 * (1 + erf r) := by
  have h0 : ∫ x in Iic (0 : ℝ), rexp (-x ^ 2) = √π / 2 := by
    have h := integral_comp_neg_Iic 0 (fun x : ℝ => rexp (-x ^ 2))
    simp only [neg_sq, neg_zero] at h
    rw [h]
    simpa using integral_gaussian_Ioi 1
  have hg : Integrable fun x : ℝ => rexp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hsub := intervalIntegral.integral_Iic_sub_Iic (hg.integrableOn (s := Iic 0))
    (hg.integrableOn (s := Iic r))
  have herf : ∫ x in (0 : ℝ)..r, rexp (-x ^ 2) = √π / 2 * erf r := by
    rw [erf]
    have : √π ≠ 0 := by positivity
    field_simp
  linarith

private theorem hasDerivAt_gaussianPrimitive (x : ℝ) :
    HasDerivAt (fun x => √π / 2 * (1 + erf x)) (rexp (-x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => rexp (-t ^ 2) := by fun_prop
  have h := ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (2 / √π)).const_add 1
    |>.const_mul (√π / 2)
  have hπ : √π ≠ 0 := by positivity
  convert h using 1
  · funext y
    rw [erf]
  · field_simp

private theorem heavisideIntegral_of_le {r y x : ℝ} (hry : r ≤ y) (hx : x ≤ r) :
    ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2) =
      ∫ u in r..y, rexp (u ^ 2) := by
  have hc : Continuous fun u : ℝ => rexp (u ^ 2) := by fun_prop
  have hfi : ∀ a b : ℝ, IntervalIntegrable
      (fun u => (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) volume a b := by
    intro a b
    have heq : (fun u => (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) =
        (Ici r).indicator fun u => rexp (u ^ 2) := by
      funext u
      by_cases hu : u ∈ Ici r <;> simp [hu]
    rw [heq, intervalIntegrable_iff]
    exact (hc.integrableOn_uIoc).indicator measurableSet_Ici
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi x r) (hfi r y)]
  have h1 : ∫ u in x..r, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2) = 0 := by
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ r := by
      simp [ae_iff, measure_singleton]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · refine hne.mono fun u hu hmem => ?_
      rw [uIoc_of_le hx] at hmem
      have hlt : u < r := lt_of_le_of_ne hmem.2 hu
      simp [show u ∉ Ici r from fun h => absurd (mem_Ici.1 h) (not_le.2 hlt)]
  rw [h1, zero_add]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hry] at hu
  simp [show u ∈ Ici r from hu.1]

private theorem heavisideIntegral_of_ge {r y x : ℝ} (hry : r ≤ y) (hx : r ≤ x) :
    ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2) =
      ∫ u in x..y, rexp (u ^ 2) := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu' : r ≤ u := le_trans (le_min hx hry) hu.1
  simp [show u ∈ Ici r from hu']

-- In the variable `x = (v - V_L - μ) / σ`, the stationary profile is `2 q τ / σ` times
-- `e^{-x²} G(x)` on `(-∞, y)`, where `G(x) = ∫_x^y H(u - r) e^{u²} du`.
private theorem integral_reducedProfile {r y : ℝ} (hry : r < y) :
    IntegrableOn (fun x => rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) (Iio y) ∧
    ∫ x in Iio y, rexp (-x ^ 2) *
      (∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) =
      √π / 2 * ∫ u in r..y, rexp (u ^ 2) * (1 + erf u) := by
  set C := ∫ u in r..y, rexp (u ^ 2) with hC
  set Gt : ℝ → ℝ := fun x => ∫ u in x..y, rexp (u ^ 2) with hGt
  set E : ℝ → ℝ := fun x => √π / 2 * (1 + erf x) with hE
  have hc : Continuous fun u : ℝ => rexp (u ^ 2) := by fun_prop
  have hcg : Continuous fun u : ℝ => rexp (-u ^ 2) := by fun_prop
  have hg : Integrable fun x : ℝ => rexp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hGtc : Continuous Gt := by
    have : Gt = fun x => -∫ u in y..x, rexp (u ^ 2) := by
      funext x
      simp only [hGt]
      rw [intervalIntegral.integral_symm]
    rw [this]
    exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) y).neg
  -- On `(-∞, r]` the inner integral is the constant `C`.
  have hleft_eq : EqOn (fun x => rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2))
      (fun x => rexp (-x ^ 2) * C) (Iic r) := by
    intro x hx
    simp only
    rw [heavisideIntegral_of_le hry.le hx]
  have hleft_int : IntegrableOn (fun x => rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) (Iic r) :=
    IntegrableOn.congr_fun ((hg.integrableOn (s := Iic r)).mul_const C) hleft_eq.symm
      measurableSet_Iic
  have hleft : ∫ x in Iic r, rexp (-x ^ 2) *
      (∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) = E r * C := by
    rw [setIntegral_congr_fun measurableSet_Iic hleft_eq, integral_mul_const,
      integral_Iic_exp_neg_sq]
  -- On `(r, y)` integrate by parts against `E`, a primitive of `e^{-x²}`.
  have hright_eq : EqOn (fun x => rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2))
      (fun x => Gt x * rexp (-x ^ 2)) (Ioo r y) := by
    intro x hx
    simp only [hGt]
    rw [heavisideIntegral_of_ge hry.le hx.1.le, mul_comm]
  have hright_int : IntegrableOn (fun x => rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) (Ioo r y) :=
    (((hGtc.mul hcg).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      hright_eq.symm measurableSet_Ioo
  have hparts : ∫ x in r..y, Gt x * rexp (-x ^ 2) =
      Gt y * E y - Gt r * E r - ∫ x in r..y, (-rexp (x ^ 2)) * E x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x y)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
      (fun x _ => hasDerivAt_gaussianPrimitive x) (hc.neg.intervalIntegrable r y)
      (hcg.intervalIntegrable r y)
  have hright : ∫ x in Ioo r y, rexp (-x ^ 2) *
      (∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) =
      -(C * E r) + ∫ x in r..y, rexp (x ^ 2) * E x := by
    rw [setIntegral_congr_fun measurableSet_Ioo hright_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hry.le, hparts]
    have hGy : Gt y = 0 := by simp [hGt]
    have hGr : Gt r = C := by simp [hGt, hC]
    rw [hGy, hGr]
    simp only [neg_mul, intervalIntegral.integral_neg, zero_mul, zero_sub, sub_neg_eq_add]
  have hunion : Iic r ∪ Ioo r y = Iio y := Iic_union_Ioo_eq_Iio hry
  have hdisj : Disjoint (Iic r) (Ioo r y) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx (not_le.2 hx'.1)
  refine ⟨hunion ▸ hleft_int.union hright_int, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioo hleft_int hright_int, hleft, hright]
  have hfin : ∫ x in r..y, rexp (x ^ 2) * E x =
      √π / 2 * ∫ u in r..y, rexp (u ^ 2) * (1 + erf u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hE]
    ring
  rw [hfin]
  ring

theorem integral_stationaryProfile (n : LIFNeuron) (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) (q : ℝ) :
    IntegrableOn (fun v => 2 * q * n.τ / σ * rexp (-((v - n.VL - μ) ^ 2) / σ ^ 2) *
      ∫ u in ((v - n.VL - μ) / σ)..((n.θ - n.VL - μ) / σ),
        (Ici ((n.Vr - n.VL - μ) / σ)).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2))
      (Iio n.θ) ∧
    ∫ v in Iio n.θ, 2 * q * n.τ / σ * rexp (-((v - n.VL - μ) ^ 2) / σ ^ 2) *
      ∫ u in ((v - n.VL - μ) / σ)..((n.θ - n.VL - μ) / σ),
        (Ici ((n.Vr - n.VL - μ) / σ)).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2) =
    q * (n.τ * √π * ∫ u in (n.Vr - n.VL - μ) / σ..(n.θ - n.VL - μ) / σ,
      rexp (u ^ 2) * (1 + erf u)) := by
  obtain ⟨s, hs⟩ := σ
  simp only
  set r := (n.Vr - n.VL - μ) / s
  set y := (n.θ - n.VL - μ) / s with hy
  have hry : r < y := (div_lt_div_iff_of_pos_right hs).2 (by linarith [n.Vr_lt_θ])
  obtain ⟨hint, hval⟩ := integral_reducedProfile hry
  set P : ℝ → ℝ := fun v => 2 * q * n.τ / s * rexp (-((v - n.VL - μ) ^ 2) / s ^ 2) *
      ∫ u in ((v - n.VL - μ) / s)..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)
    with hP
  set φ : ℝ → ℝ := fun x => s * x + (n.VL + μ) with hφ
  have himage : φ '' Iio y = Iio n.θ := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : s * x < s * y := mul_lt_mul_of_pos_left hx hs
      have h2 : s * y = n.θ - n.VL - μ := by rw [hy]; field_simp
      simp only [hφ, mem_Iio]
      linarith
    · intro hv
      refine ⟨(v - n.VL - μ) / s, ?_, ?_⟩
      · exact (div_lt_div_iff_of_pos_right hs).2 (by simp only [mem_Iio] at hv; linarith)
      · simp only [hφ]
        field_simp
        ring
  have hderiv : ∀ x ∈ Iio y, HasDerivWithinAt φ s (Iio y) x := fun x _ => by
    have h := ((hasDerivAt_id x).const_mul s).add_const (n.VL + μ)
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn φ (Iio y) := fun x _ x' _ h => by
    simp only [hφ] at h
    exact mul_left_cancel₀ hs.ne' (by linarith)
  have hcomp : (fun x => |s| • P (φ x)) = fun x => 2 * q * n.τ * (rexp (-x ^ 2) *
      ∫ u in x..y, (Ici r).indicator (fun _ => (1 : ℝ)) u * rexp (u ^ 2)) := by
    funext x
    have hx : (φ x - n.VL - μ) / s = x := by
      simp only [hφ]
      field_simp
      ring
    have hx2 : -((φ x - n.VL - μ) ^ 2) / s ^ 2 = -x ^ 2 := by
      rw [neg_div, ← div_pow, hx]
    simp only [hP]
    rw [hx, hx2, abs_of_pos hs, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio hderiv
      hinj, hcomp]
    exact hint.const_mul _
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hderiv hinj, hcomp,
      integral_const_mul, hval]
    ring

/-- **Self-consistency equations of a population network.** Let a network be partitioned into
$P$ populations of leaky integrate-and-fire neurons, all with the same parameters and so with the
same Ricciardi transfer function $\phi$, where population $i$ receives input of mean $\mu_i(Q)$
and noise intensity $\sigma_i(Q)$ that depend on the vector $Q = (Q_1, \dots, Q_P)$ of population
rates. The rate vector $Q$ is self-consistent when $Q_i = \phi(\mu_i(Q), \sigma_i(Q))$ for every
$i = 1, \dots, P$. The noise intensities are positive by their type.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`fokker-planck-population-density-of-integrate-and-fire-neurons/`
`ricciardi-transfer-function-and-self-consistent-population-rates.md`,
which credits [G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, *The dynamic
brain: from spiking neurons to neural masses and cortical fields* (section "The mean-field model"
(Equations 29–33))][deco2008dynamic] (not read; unverified) and [N. Brunel and V. Hakim, *Fast
global oscillations in networks of integrate-and-fire neurons with low firing
rates*][brunel1999fast] (not read; unverified). -/
def IsSelfConsistent {P : ℕ} (n : LIFNeuron) (μ : Fin P → (Fin P → ℝ) → ℝ)
    (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ}) (Q : Fin P → ℝ) : Prop :=
  ∀ i, Q i = transferFunction n (μ i Q) (σ i Q)

theorem isSelfConsistent_iff {P : ℕ} (n : LIFNeuron) (μ : Fin P → (Fin P → ℝ) → ℝ)
    (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ}) (Q : Fin P → ℝ) :
    IsSelfConsistent n μ σ Q ↔ ∀ i, Q i = transferFunction n (μ i Q) (σ i Q) := by
  rw [IsSelfConsistent]

/-- **Relaxation dynamics of a population network.** Let a network be partitioned into $P$
populations of leaky integrate-and-fire neurons, all with the same parameters and so with the
same Ricciardi transfer function $\phi$, where population $i$ receives input of mean $\mu_i(Q)$
and noise intensity $\sigma_i(Q)$ that depend on the vector $Q = (Q_1, \dots, Q_P)$ of population
rates, and let $\tau_1, \dots, \tau_P > 0$ be time constants. The relaxation dynamics
$\tau_i \dot Q_i = -Q_i + \phi(\mu_i(Q), \sigma_i(Q))$ reads $\dot Q = F(Q)$, and this is its
right-hand side $F$, whose component $i$ is
$F_i(Q) = \big(-Q_i + \phi(\mu_i(Q), \sigma_i(Q))\big)/\tau_i$. Encoding the dynamics by this
right-hand side is introduced here. The noise intensities and the time constants are positive by
their types.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`fokker-planck-population-density-of-integrate-and-fire-neurons/`
`ricciardi-transfer-function-and-self-consistent-population-rates.md`,
which credits [G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, *The dynamic
brain: from spiking neurons to neural masses and cortical fields* (section "The mean-field model"
(Equations 29–33))][deco2008dynamic] (not read; unverified) and [N. Brunel and V. Hakim, *Fast
global oscillations in networks of integrate-and-fire neurons with low firing
rates*][brunel1999fast] (not read; unverified). -/
noncomputable def relaxationField {P : ℕ} (n : LIFNeuron) (μ : Fin P → (Fin P → ℝ) → ℝ)
    (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ}) (τ : Fin P → {τ : ℝ // 0 < τ})
    (Q : Fin P → ℝ) : Fin P → ℝ :=
  fun i => (-Q i + transferFunction n (μ i Q) (σ i Q)) / τ i

theorem relaxationField_apply {P : ℕ} (n : LIFNeuron) (μ : Fin P → (Fin P → ℝ) → ℝ)
    (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ}) (τ : Fin P → {τ : ℝ // 0 < τ})
    (Q : Fin P → ℝ) (i : Fin P) :
    relaxationField n μ σ τ Q i = (-Q i + transferFunction n (μ i Q) (σ i Q)) / τ i := by
  rw [relaxationField]

theorem isSelfConsistent_iff_relaxationField_eq_zero {P : ℕ} (n : LIFNeuron)
    (μ : Fin P → (Fin P → ℝ) → ℝ) (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ})
    (τ : Fin P → {τ : ℝ // 0 < τ}) (Q : Fin P → ℝ) :
    IsSelfConsistent n μ σ Q ↔ relaxationField n μ σ τ Q = 0 := by
  rw [isSelfConsistent_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [relaxationField_apply, Pi.zero_apply, div_eq_zero_iff, neg_add_eq_zero]
  simp [(τ i).2.ne']

theorem isSelfConsistent_iff_hasDerivAt_const {P : ℕ} (n : LIFNeuron)
    (μ : Fin P → (Fin P → ℝ) → ℝ) (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ})
    (τ : Fin P → {τ : ℝ // 0 < τ}) (Q : Fin P → ℝ) :
    IsSelfConsistent n μ σ Q ↔
      ∀ t : ℝ, HasDerivAt (fun _ : ℝ => Q) (relaxationField n μ σ τ Q) t := by
  rw [isSelfConsistent_iff_relaxationField_eq_zero n μ σ τ Q]
  constructor
  · intro h t
    rw [h]
    exact hasDerivAt_const t Q
  · intro h
    exact (h 0).unique (hasDerivAt_const 0 Q)

end Domains.Biology.Neuroscience.RicciardiTransfer
