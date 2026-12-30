/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The joint wavelet prior for NMR spectra

Integrating the coefficients and thresholds before their precisions leaves independent
gamma integrals. Truncation only decreases this finite mass, and the strict constraints
contain a neighborhood of the zero coefficient vector with thresholds below the baseline.
-/

open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.Biochemistry.NMRSpectrum

noncomputable section

variable {p n : ℕ}

/-- Prior parameters for `p` wavelet coefficients. Coordinates at the same resolution may
share the same values of `c` and `d`. The precision rates are `b/2` and `d i/2`. -/
public structure Hyperparameters (p : ℕ) where
  /-- Global precision shape. -/
  a : ℝ
  /-- Twice the global precision rate. -/
  b : ℝ
  /-- Local precision shapes. -/
  c : Fin p → ℝ
  /-- Twice the local precision rates. -/
  d : Fin p → ℝ
  /-- Multiplier of the global precision for the latent thresholds. -/
  r : ℝ
  /-- Upper bound on each threshold. -/
  h : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : ∀ i, 0 < c i
  hd : ∀ i, 0 < d i
  hr : 0 < r
  hh : h < 0

/-- Coordinates `((λ, ψ), (θ, τ))` of the joint prior: global and local precisions,
wavelet coefficients and lower bounds on the reconstructed signal. -/
public abbrev Parameters (p n : ℕ) :=
  (ℝ × (Fin p → ℝ)) × (Fin p → ℝ) × (Fin n → ℝ)

private def gammaFactor (a b : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun x => x ^ (a - 1) * exp (-(b / 2 * x))

private theorem gammaFactor_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gammaFactor a b) :=
  (integrableOn_rpow_mul_exp_neg_mul_Ioi ha (half_pos hb)).integrable_indicator measurableSet_Ioi

private theorem gammaFactor_nonneg (a b x : ℝ) : 0 ≤ gammaFactor a b x := by
  by_cases hx : 0 < x
  · rw [gammaFactor, indicator_of_mem hx]
    positivity
  · rw [gammaFactor, indicator_of_notMem hx]

private def bell (r q m x : ℝ) : ℝ := √q * exp (-(q * r / 2) * (x - m) ^ 2)

private theorem bell_integrable {r : ℝ} (hr : 0 < r) (q m : ℝ) : Integrable (bell r q m) := by
  by_cases hq : 0 < q
  · exact ((integrable_exp_neg_mul_sq (half_pos (mul_pos hq hr))).comp_sub_right m).const_mul _
  · have hz : bell r q m = fun _ => 0 := by
      ext; simp [bell, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hq)]
    rw [hz]
    exact integrable_zero ..

private theorem integral_bell {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : 0 < q) (m : ℝ) :
    ∫ x, bell r q m x = √(2 * π / r) := by
  unfold bell
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => exp (-(q * r / 2) * x ^ 2)) m, integral_gaussian, ← Real.sqrt_mul hq.le]
  congr 1
  field_simp

private def rates (H : Hyperparameters p) (q : ℝ × (Fin p → ℝ)) :=
  gammaFactor H.a H.b q.1 * ∏ i, gammaFactor (H.c i) (H.d i) (q.2 i)

private def bells (H : Hyperparameters p) (q : ℝ × (Fin p → ℝ))
    (z : (Fin p → ℝ) × (Fin n → ℝ)) :=
  (∏ i, bell 1 (q.1 * q.2 i) 0 (z.1 i)) * ∏ j, bell H.r q.1 H.h (z.2 j)

private def envelope (H : Hyperparameters p) (z : Parameters p n) :=
  rates H z.1 * bells H z.1 z.2

private theorem rates_integrable (H : Hyperparameters p) : Integrable (rates H) := by
  exact (gammaFactor_integrable H.ha H.hb).mul_prod
    (Integrable.fintype_prod (fun i => gammaFactor_integrable (H.hc i) (H.hd i)))

private theorem bells_integrable (H : Hyperparameters p) (q : ℝ × (Fin p → ℝ)) :
    Integrable (bells (n := n) H q) := by
  exact (Integrable.fintype_prod (fun i => bell_integrable one_pos (q.1 * q.2 i) 0)).mul_prod
    (Integrable.fintype_prod (fun _ : Fin n => bell_integrable H.hr q.1 H.h))

private theorem integral_bells (H : Hyperparameters p) (q : ℝ × (Fin p → ℝ))
    (hq : 0 < q.1) (hψ : ∀ i, 0 < q.2 i) :
    ∫ z, bells (n := n) H q z = √(2 * π / 1) ^ p * √(2 * π / H.r) ^ n := by
  unfold bells
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun x : Fin p → ℝ => ∏ i, bell 1 (q.1 * q.2 i) 0 (x i))
    (fun x : Fin n → ℝ => ∏ i, bell H.r q.1 H.h (x i)),
    integral_fintype_prod_volume_eq_prod (fun i : Fin p => bell 1 (q.1 * q.2 i) 0),
    integral_fintype_prod_volume_eq_prod (fun _ : Fin n => bell H.r q.1 H.h)]
  simp [integral_bell H.hr hq, fun i => integral_bell one_pos (mul_pos hq (hψ i))]

private theorem envelope_nonneg (H : Hyperparameters p) (z : Parameters p n) :
    0 ≤ envelope H z := by
  refine mul_nonneg (mul_nonneg (gammaFactor_nonneg ..)
    (Finset.prod_nonneg fun _ _ => gammaFactor_nonneg ..)) ?_
  unfold bells bell
  positivity

private theorem envelope_integrable (H : Hyperparameters p) :
    Integrable (envelope (n := n) H) := by
  have hm : Measurable (envelope (n := n) H) := by
    have hg (a b : ℝ) : Measurable (gammaFactor a b) :=
      Measurable.indicator (by fun_prop) measurableSet_Ioi
    unfold envelope rates bells bell
    fun_prop
  rw [Measure.volume_eq_prod, integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall fun q => (bells_integrable (n := n) H q).const_mul (rates H q), ?_⟩
  refine ((rates_integrable H).mul_const (√(2 * π / 1) ^ p * √(2 * π / H.r) ^ n)).congr
    (.of_forall fun q => ?_)
  simp_rw [Real.norm_of_nonneg (envelope_nonneg H _)]
  simp only [envelope, integral_const_mul]
  by_cases hq : 0 < q.1
  · by_cases hψ : ∀ i, 0 < q.2 i
    · rw [integral_bells H q hq hψ]
    · push Not at hψ
      obtain ⟨i, hi⟩ := hψ
      have hz : (∏ j, gammaFactor (H.c j) (H.d j) (q.2 j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (not_lt.mpr hi) _)
      simp [rates, hz]
  · simp [rates, gammaFactor, hq]

variable (H : Hyperparameters p) (V : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- The unnormalized density in `((λ, ψ), (θ, τ))` coordinates, relative to product
Lebesgue measure. `V` synthesizes the uncatalogued signal from its coefficients. The
precisions must be positive, and each threshold lies below both that signal and `h`.

Source: W. Astle, M. De Iorio, S. Richardson and D. Stephens, *A Bayesian Model of NMR
Spectra for the Deconvolution and Quantification of Metabolites in Complex Biological
Mixtures*, arXiv:1105.2204, §2, Lemma 1 (not read; unverified). -/
@[expose] public def priorKernel : Parameters p n → ℝ :=
  {z : Parameters p n | (0 < z.1.1 ∧ ∀ i, 0 < z.1.2 i) ∧
    ∀ j, z.2.2 j ≤ V z.2.1 j ∧ z.2.2 j ≤ H.h}.indicator fun z =>
      let l := z.1.1
      let ψ := z.1.2
      let θ := z.2.1
      let τ := z.2.2
      l ^ (H.a + ((p : ℝ) + n) / 2 - 1) *
        (∏ i, ψ i ^ (H.c i - 1 / 2) * exp (-(ψ i * H.d i / 2))) *
        exp (-(l / 2) * (H.b + ∑ i, ψ i * θ i ^ 2 + H.r * ∑ j, (τ j - H.h) ^ 2))

private theorem rates_eq (l : ℝ) (ψ : Fin p → ℝ) (hl : 0 < l) (hψ : ∀ i, 0 < ψ i) :
    rates H (l, ψ) = l ^ (H.a - 1) * exp (-(l / 2) * H.b) *
      ∏ i, ψ i ^ (H.c i - 1) * exp (-(ψ i * H.d i / 2)) := by
  simp only [rates, gammaFactor, indicator_of_mem (show l ∈ Ioi (0 : ℝ) from hl),
    show -(H.b / 2 * l) = -(l / 2) * H.b by ring]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [indicator_of_mem (show ψ i ∈ Ioi (0 : ℝ) from hψ i)]
  rw [show -(H.d i / 2 * ψ i) = -(ψ i * H.d i / 2) by ring]

private theorem bells_eq (l : ℝ) (ψ θ : Fin p → ℝ) (τ : Fin n → ℝ) (hl : 0 < l) :
    bells H (l, ψ) (θ, τ) = (√l ^ p * ∏ i, √(ψ i)) *
      exp (-(l / 2) * ∑ i, ψ i * θ i ^ 2) *
      (√l ^ n * exp (-(l / 2) * H.r * ∑ j, (τ j - H.h) ^ 2)) := by
  unfold bells bell
  simp only [Real.sqrt_mul hl.le, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, sub_zero, mul_one, ← Real.exp_sum]
  simp only [Finset.mul_sum, show ∀ i, -(l * ψ i / 2) * θ i ^ 2 = -(l / 2) * (ψ i * θ i ^ 2)
    by intro; ring, show -(l * H.r / 2) = -(l / 2) * H.r by ring]

private theorem envelope_eq (l : ℝ) (ψ θ : Fin p → ℝ) (τ : Fin n → ℝ)
    (hl : 0 < l) (hψ : ∀ i, 0 < ψ i) :
    envelope H ((l, ψ), θ, τ) = l ^ (H.a + ((p : ℝ) + n) / 2 - 1) *
      (∏ i, ψ i ^ (H.c i - 1 / 2) * exp (-(ψ i * H.d i / 2))) *
      exp (-(l / 2) * (H.b + ∑ i, ψ i * θ i ^ 2 + H.r * ∑ j, (τ j - H.h) ^ 2)) := by
  have hp : l ^ (H.a + ((p : ℝ) + n) / 2 - 1) = l ^ (H.a - 1) * √l ^ p * √l ^ n := by
    rw [show H.a + ((p : ℝ) + n) / 2 - 1 = H.a - 1 + 1 / 2 * p + 1 / 2 * n by ring,
      Real.rpow_add hl, Real.rpow_add hl, Real.rpow_mul_natCast hl.le,
      Real.rpow_mul_natCast hl.le, Real.sqrt_eq_rpow]
  have hq (i : Fin p) : ψ i ^ (H.c i - 1 / 2) = ψ i ^ (H.c i - 1) * √(ψ i) := by
    rw [show H.c i - 1 / 2 = H.c i - 1 + 1 / 2 by ring, Real.rpow_add (hψ i),
      Real.sqrt_eq_rpow]
  change rates H (l, ψ) * bells H (l, ψ) (θ, τ) = _
  rw [rates_eq H l ψ hl hψ, bells_eq H l ψ θ τ hl, hp, mul_add, mul_add, Real.exp_add,
    Real.exp_add, ← mul_assoc (-(l / 2)) H.r]
  simp only [hq, Finset.prod_mul_distrib]
  ring

private theorem priorKernel_eq : priorKernel H V =
    {z : Parameters p n | (0 < z.1.1 ∧ ∀ i, 0 < z.1.2 i) ∧
      ∀ j, z.2.2 j ≤ V z.2.1 j ∧ z.2.2 j ≤ H.h}.indicator (envelope H) := by
  refine Set.indicator_congr ?_
  rintro ⟨⟨l, ψ⟩, θ, τ⟩ ⟨⟨hl, hψ⟩, _⟩
  exact (envelope_eq H l ψ θ τ hl hψ).symm

private theorem priorKernel_integrable : Integrable (priorKernel H V) := by
  rw [priorKernel_eq]
  apply (envelope_integrable H).indicator
  have hV := V.continuous_of_finiteDimensional
  simp only [ofPred_and, ofPred_forall]
  exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop))).inter
      (MeasurableSet.iInter fun _ => (measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))

private theorem priorKernel_nonneg : 0 ≤ priorKernel H V := by
  rw [priorKernel_eq]
  exact Set.indicator_nonneg fun z _ => envelope_nonneg H z

private theorem priorKernel_pos : 0 < ∫ z, priorKernel H V z := by
  rw [integral_pos_iff_support_of_nonneg (priorKernel_nonneg H V) (priorKernel_integrable H V)]
  let U := {z : Parameters p n | (0 < z.1.1 ∧ ∀ i, 0 < z.1.2 i) ∧
    ∀ j, z.2.2 j < V z.2.1 j ∧ z.2.2 j < H.h}
  have hV := V.continuous_of_finiteDimensional
  have ho : IsOpen U := by
    simp only [U, ofPred_and, ofPred_forall]
    exact ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop))).inter
        (isOpen_iInter_of_finite fun _ => (isOpen_lt (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (by fun_prop) (by fun_prop)))
  have hn : U.Nonempty := by
    refine ⟨((1, fun _ => 1), 0, fun _ => H.h - 1), ⟨one_pos, fun _ => one_pos⟩, fun j => ?_⟩
    simp only [map_zero, Pi.zero_apply]
    constructor <;> linarith [H.hh]
  have : (volume : Measure (Fin p → ℝ)).IsOpenPosMeasure := inferInstance
  have : (volume : Measure (Fin n → ℝ)).IsOpenPosMeasure := inferInstance
  have : SFinite (volume : Measure ((Fin p → ℝ) × (Fin n → ℝ))) := inferInstance
  refine (ho.measure_pos volume hn).trans_le (measure_mono ?_)
  rintro z ⟨⟨hl, hψ⟩, hτ⟩
  apply Function.mem_support.mpr
  rw [priorKernel, Set.indicator_of_mem (by
    exact ⟨⟨hl, hψ⟩, fun j => ⟨(hτ j).1.le, (hτ j).2.le⟩⟩)]
  exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hl _)
    (Finset.prod_pos fun i _ => mul_pos (Real.rpow_pos_of_pos (hψ i) _) (exp_pos _)))
    (exp_pos _)).ne'

/-- The joint Lebesgue law of the precisions, coefficients and thresholds, obtained by
normalizing `priorKernel` once over all four variables. -/
@[expose] public def waveletPrior : Measure (Parameters p n) :=
  volume.withDensity fun z => ENNReal.ofReal (priorKernel H V z / ∫ w, priorKernel H V w)

/-- **Properness of the joint wavelet prior.** For any finite linear synthesis `V`, positive
`a, b, c i, d i, r` and negative `h`, the nonnegative truncated density has a strictly positive,
finite integral and its normalization is a probability measure. No rank condition on `V` is
needed.

Source: W. Astle, M. De Iorio, S. Richardson and D. Stephens, *A Bayesian Model of NMR
Spectra for the Deconvolution and Quantification of Metabolites in Complex Biological
Mixtures*, arXiv:1105.2204, §2, Lemma 1 (not read; unverified). -/
public theorem waveletPrior_proper :
    0 ≤ priorKernel H V ∧ Integrable (priorKernel H V) ∧
      0 < (∫ z, priorKernel H V z) ∧ IsProbabilityMeasure (waveletPrior H V) := by
  have hi := priorKernel_integrable H V
  have hn := priorKernel_nonneg H V
  have hp := priorKernel_pos H V
  refine ⟨hn, hi, hp, ⟨?_⟩⟩
  rw [waveletPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (ae_of_all _ fun x => div_nonneg (hn x) hp.le), integral_div, div_self hp.ne',
    ENNReal.ofReal_one]

end
end Domains.Biology.Biochemistry.NMRSpectrum
