/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import MathlibExt.Probability.Distributions.Gamma

/-!
# Gamma law of a power of a homogeneous function

For an exponential density in a positive integer power of a positively homogeneous function,
that power has a gamma law. The ambient measure is an additive Haar measure.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Real Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

private lemma not_integrable_exp_of_nonneg_coeff (hn : 0 < finrank ℝ E)
    {f : E → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (h : Integrable (fun x => exp (-r * f x)) ν) :
    ¬ Integrable (fun x => exp (s * f x)) ν := by
  intro h'
  -- The two exponentials together dominate one, even for signed f.
  have hi : Integrable (fun _ : E => (1 : ℝ)) ν := by
    refine (h.add h').mono' aestronglyMeasurable_const (ae_of_all _ fun x => ?_)
    rw [norm_one, Pi.add_apply]
    rcases le_total (f x) 0 with hx | hx
    · exact le_add_of_le_of_nonneg (one_le_exp (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr hr.le) hx)) (exp_pos _).le
    · exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp (mul_nonneg hs hx))
  have : IsFiniteMeasure ν := (integrable_const_iff.mp hi).resolve_left one_ne_zero
  have hz := Measure.integral_comp_smul_of_nonneg ν (fun _ => (1 : ℝ)) 0 (hR := le_rfl)
  apply (measureReal_univ_pos (μ := ν)).ne'
  simpa [zero_pow hn.ne'] using hz

/-- Let $d$ be positively homogeneous on a real vector space of finite dimension $n>0$.
For a centre $w$, a scale $σ>0$ and an integer $i>0$, suppose $d^i$ is measurable and a
probability measure has Haar density $c\exp(-d(x-w)^i/(iσ^i))$ with $c>0$. Then $d(x-w)^i$
has gamma shape $n/i$ and rate $1/(iσ^i)$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(distance law). The translated Haar measure formulation is derived here. -/
theorem hasLaw_pow_of_homogeneous_exp_density (hn : 0 < finrank ℝ E) {i : ℕ} (hi : 0 < i)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) (d : E → ℝ) (w : E)
    (hd : Measurable fun x => d x ^ i) (hom : ∀ a : ℝ, 0 ≤ a → ∀ x, d (a • x) = a * d x)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : μ = ν.withDensity fun x => ENNReal.ofReal
      (c * exp (-(d (x - w) ^ i) / (i * σ ^ i)))) :
    HasLaw (fun x => d (x - w) ^ i)
      (gammaMeasure (finrank ℝ E / (i : ℝ)) ((i : ℝ) * σ ^ i)⁻¹) μ := by
  let r := ((i : ℝ) * σ ^ i)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < (finrank ℝ E : ℝ) / i := by positivity
  let Y := fun x => d (x - w) ^ i
  have hY : Measurable Y := hd.comp (measurable_id.sub_const w)
  have hprob := (Measure.isProbabilityMeasure_map_iff (μ := μ) hY.aemeasurable).mpr inferInstance
  refine ⟨hY.aemeasurable, eq_gammaMeasure_of_mgf_eq ha hr ?_⟩
  -- Translate to the origin and combine the exponential factors.
  have hM (t : ℝ) : mgf id (μ.map Y) t = c * ∫ x, exp ((t - r) * d x ^ i) ∂ν := by
    rw [mgf_map hY.aemeasurable (by fun_prop), mgf, hμ,
      integral_withDensity_eq_integral_toReal_smul (by change Measurable (fun x =>
        ENNReal.ofReal (c * exp (-(Y x) / (i * σ ^ i)))); fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul,
      ← integral_sub_right_eq_self (μ := ν) (fun x => c * exp ((t - r) * d x ^ i)) w]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, id_eq, Y, ENNReal.toReal_ofReal (by positivity :
      0 ≤ c * exp (-(d (x - w) ^ i) / (i * σ ^ i))), smul_eq_mul, mul_assoc, ← exp_add]
    unfold r
    congr 2
    ring
  have h0 := hM 0
  rw [mgf_zero, zero_sub] at h0
  funext t
  rw [hM]
  by_cases ht : t < r
  · -- A dilation changes the rate from r to r - t.
    let b := (r - t) / r
    let a := b ^ (1 / (i : ℝ))
    have hb : 0 < b := div_pos (sub_pos.mpr ht) hr
    have hp : 0 < a := rpow_pos_of_pos hb _
    have hi' : (i : ℝ) ≠ 0 := by positivity
    have hai : a ^ i = b := by
      rw [show a = b ^ (1 / (i : ℝ)) from rfl, ← rpow_mul_natCast hb.le,
        div_mul_cancel₀ _ hi', rpow_one]
    have hscale (x : E) : exp ((t - r) * d x ^ i) = exp (-r * d (a • x) ^ i) := by
      rw [hom a hp.le, mul_pow, hai, ← mul_assoc, show -r * b = t - r by
        unfold b; field_simp; ring]
    simp_rw [hscale]
    rw [Measure.integral_comp_smul_of_nonneg ν (fun x => exp (-r * d x ^ i)) a (hR := hp.le),
      smul_eq_mul, mul_left_comm, ← h0, mul_one, mgf_gammaMeasure_of_lt ha hr ht,
      ← inv_div, inv_rpow hb.le, ← rpow_mul_natCast hb.le]
    congr 2
    ring
  · have hbase : Integrable (fun x => exp (-r * d x ^ i)) ν := by
      by_contra h
      rw [integral_undef h, mul_zero] at h0
      exact one_ne_zero h0
    rw [integral_undef (not_integrable_exp_of_nonneg_coeff hn hr (sub_nonneg.mpr (le_of_not_gt ht))
      hbase), mul_zero, mgf]
    exact (integral_undef (not_integrable_exp_mul_gammaMeasure ha hr (le_of_not_gt ht))).symm

/-- On $\mathbb R^e$ with $e>0$, for $i>0$ integral and $σ,c>0$, the probability density
$c\exp(-\|x-w\|_2^i/(iσ^i))$ gives $\|x-w\|_2^i$ gamma shape $e/i$ and rate $1/(iσ^i)$.

Source: ATLAS, *Tropical Laplace distribution on the tropical projective torus*
(distance law, Euclidean comparison). The extension to all positive powers is derived here. -/
theorem hasLaw_euclidean_norm_pow_of_exp_density {e i : ℕ} (he : 0 < e) (hi : 0 < i)
    {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) (w : EuclideanSpace ℝ (Fin e))
    {μ : Measure (EuclideanSpace ℝ (Fin e))} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x => ENNReal.ofReal
      (c * exp (-(‖x - w‖ ^ i) / (i * σ ^ i)))) :
    HasLaw (fun x => ‖x - w‖ ^ i) (gammaMeasure (e / (i : ℝ)) ((i : ℝ) * σ ^ i)⁻¹) μ := by
  simpa only [finrank_euclideanSpace_fin] using hasLaw_pow_of_homogeneous_exp_density
    (by rwa [finrank_euclideanSpace_fin]) hi hσ hc (‖·‖) w (by fun_prop)
    (fun a ha x => by rw [norm_smul, Real.norm_of_nonneg ha]) hμ

end ProbabilityTheory
