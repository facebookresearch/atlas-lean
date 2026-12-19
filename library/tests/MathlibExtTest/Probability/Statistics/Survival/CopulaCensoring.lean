/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.CopulaCensoring
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real MathlibExt.Probability
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

namespace MathlibExtTest.Probability.Statistics.Survival.CopulaCensoring

-- Independent exponential survival and censoring times with rates `r` and `κ`.
private theorem expPair_marginals {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    ((expMeasure r).prod (expMeasure κ)).fst = expMeasure r ∧
      ((expMeasure r).prod (expMeasure κ)).snd = expMeasure κ := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  exact ⟨by simp, by simp⟩

-- The exponential law has the density `exponentialPDFReal`.
private theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity fun t => ENNReal.ofReal (exponentialPDFReal r t) :=
  rfl

/-- **Independent exponential times: the observed-failure density.** For independent exponential
survival and censoring times with rates `r, κ > 0`, the sub-density of `(Y, Δ = 1)` is
`f_T(y) {1 - F_C(y)}`, which is `r e^{-(r + κ) y}` for `y ≥ 0` and `0` for `y < 0`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {B : Set ℝ} (hB : MeasurableSet B) :
    jointCensoredObsLaw ((expMeasure r).prod (expMeasure κ)) (B ×ˢ {true}) =
      ∫⁻ y in B, ENNReal.ofReal (if 0 ≤ y then r * exp (-((r + κ) * y)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  rw [(hpage.2.2.2.2 (by simp)).2.1 B hB, (expPair_marginals hr hκ).2]
  refine lintegral_congr fun y => ?_
  rw [cdf_expMeasure_eq hκ, exponentialPDFReal, gammaPDFReal]
  split_ifs with hy
  · simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    rw [sub_sub_cancel, mul_assoc, ← exp_add]
    ring_nf
  · simp

/-- **Independent exponential times: the probability of an observed failure.** For independent
exponential survival and censoring times with rates `r, κ > 0`, `P(Δ = 1) = r / (r + κ)`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    jointCensoredObsLaw ((expMeasure r).prod (expMeasure κ)) (univ ×ˢ {true}) =
      ENNReal.ofReal (r / (r + κ)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hrk : 0 < r + κ := add_pos hr hκ
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  rw [(hpage.2.2.2.2 (by simp)).2.1 univ MeasurableSet.univ,
    (expPair_marginals hr hκ).2, setLIntegral_univ]
  have h : ∀ y, ENNReal.ofReal (exponentialPDFReal r y * (1 - cdf (expMeasure κ) y)) =
      ENNReal.ofReal (r / (r + κ)) * exponentialPDF (r + κ) y := by
    intro y
    rw [exponentialPDF, ← ENNReal.ofReal_mul (div_nonneg hr.le hrk.le), cdf_expMeasure_eq hκ,
      exponentialPDFReal, exponentialPDFReal, gammaPDFReal, gammaPDFReal]
    split_ifs with hy
    · simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
      congr 1
      rw [sub_sub_cancel, mul_assoc, ← exp_add]
      field_simp
      ring_nf
    · simp
  simp_rw [h]
  rw [lintegral_const_mul (f := exponentialPDF (r + κ)) _
      (measurable_exponentialPDFReal (r + κ)).ennreal_ofReal,
    lintegral_exponentialPDF_eq_one hrk, mul_one]

/-- **Independent exponential times satisfy the hypotheses of the joint-density case.** For
independent exponential times with rates `r, κ > 0` and the independence copula `u v`, the joint
law has a density and the copula has continuous first partial derivatives, so the conditional
distribution function of `C` given `T = t` is `h_{C|T}(F_C(c) | F_T(t)) = F_C(c)` for almost every
`t`. -/
example {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (c : ℝ) :
    ∀ᵐ t ∂(expMeasure r),
      condCDF ((expMeasure r).prod (expMeasure κ)) t c = cdf (expMeasure κ) c := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hκ
  have hac : (expMeasure r).prod (expMeasure κ) ≪ volume := by
    rw [Measure.volume_eq_prod]
    exact (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have hμ𝒞 : ∀ t c', ((expMeasure r).prod (expMeasure κ)).real (Iic t ×ˢ Iic c') =
      (fun u v : ℝ => u * v) (cdf ((expMeasure r).prod (expMeasure κ)).fst t)
        (cdf ((expMeasure r).prod (expMeasure κ)).snd c') := by
    intro t c'
    rw [(expPair_marginals hr hκ).1, (expPair_marginals hr hκ).2, measureReal_prod_prod,
      cdf_eq_real, cdf_eq_real]
  have hder₁ : ∀ u v : ℝ, deriv (fun u' => u' * v) u = v := fun u v =>
    (hasDerivAt_mul_const v).deriv
  have hder₂ : ∀ u v : ℝ, deriv (fun v' => u * v') v = u := fun u v =>
    (hasDerivAt_const_mul u).deriv
  have hpage := copula_dependent_censoring_observed_density ((expMeasure r).prod (expMeasure κ))
    (fT := exponentialPDFReal r) (fC := exponentialPDFReal κ) (exponentialPDFReal_nonneg hr)
    (exponentialPDFReal_nonneg hκ) (measurable_exponentialPDFReal r)
    (measurable_exponentialPDFReal κ)
    (by rw [(expPair_marginals hr hκ).1, expMeasure_eq_withDensity])
    (by rw [(expPair_marginals hr hκ).2, expMeasure_eq_withDensity])
  have h := (hpage.2.2.1 hac (fun u v : ℝ => u * v) isCopula_mul hμ𝒞
    (fun u _ v _ => (hasDerivAt_mul_const v).differentiableAt)
    (fun u _ v _ => (hasDerivAt_const_mul u).differentiableAt)
    (by simp only [hder₁]; exact continuous_snd.continuousOn)
    (by simp only [hder₂]; exact continuous_fst.continuousOn)).2.1 c
  rw [(expPair_marginals hr hκ).1] at h
  simp only [hder₁, (expPair_marginals hr hκ).2] at h
  exact h

/-! ### A dependent example -/

-- The mass of a law with density `1_{[0, 1]} f` on `(-∞, t]`.
private theorem withDensity_indicator01_Iic {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (t : ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator f x)) (Iic t) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..max 0 (min t 1), f x) := by
  have hind : (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator f x)) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [withDensity_apply _ measurableSet_Iic, hind, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  rcases lt_or_ge t 0 with ht | ht
  · have he : Icc (0 : ℝ) 1 ∩ Iic t = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro h0 _
      linarith
    rw [he, Measure.restrict_empty, lintegral_zero_measure,
      max_eq_left (by linarith [min_le_left t 1]), intervalIntegral.integral_same,
      ENNReal.ofReal_zero]
  · have hb0 : 0 ≤ min t 1 := le_min ht zero_le_one
    have hb1 : min t 1 ≤ 1 := min_le_right t 1
    have he : Icc (0 : ℝ) 1 ∩ Iic t = Icc 0 (min t 1) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, ht'⟩
        exact ⟨h0, ht', h1⟩
      · rintro ⟨h0, ht', h1⟩
        exact ⟨⟨h0, h1⟩, ht'⟩
    rw [he, max_eq_right hb0, intervalIntegral.integral_of_le hb0, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hf0 x ⟨hx.1, hx.2.trans hb1⟩

-- Interval integrals of the four densities.
private theorem fgmIntegral_two_mul_one_sub (a : ℝ) :
    ∫ x in (0 : ℝ)..a, 2 * (1 - x) = 2 * a - a ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 2 * x - x ^ 2) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => 2 * (1 - x)).intervalIntegrable _ _)]
  · ring
  · convert ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_pow 2 x) using 1
    push_cast
    ring

-- (continued)
private theorem fgmIntegral_two_mul (a : ℝ) : ∫ x in (0 : ℝ)..a, 2 * x = a ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x ^ 2) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => 2 * x).intervalIntegrable _ _)]
  · ring
  · convert hasDerivAt_pow 2 x using 1
    push_cast
    ring

-- (continued)
private theorem fgmIntegral_one_sub (a : ℝ) : ∫ x in (0 : ℝ)..a, (1 - x) = a - a ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x - x ^ 2 / 2) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable _ _)]
  · ring
  · convert (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
    push_cast
    ring

-- (continued)
private theorem fgmIntegral_self (a : ℝ) : ∫ x in (0 : ℝ)..a, x = a ^ 2 / 2 := by
  rw [integral_id]
  ring

-- The law on `ℝ` with density `1_{[0, 1]} f`.
private noncomputable def lawOn01 (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator f x)

-- `lawOn01 f` is s-finite.
private instance (f : ℝ → ℝ) : SFinite (lawOn01 f) := by
  unfold lawOn01
  infer_instance

-- The total mass of `lawOn01 f`.
private theorem lawOn01_univ {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    lawOn01 f univ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, f x) := by
  have hind : (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator f x)) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [lawOn01, withDensity_apply _ MeasurableSet.univ, hind, lintegral_indicator measurableSet_Icc,
    Measure.restrict_univ, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hf0 x hx

-- The mass of `lawOn01 f` on `(-∞, t]`.
private theorem lawOn01_Iic {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (t : ℝ) : lawOn01 f (Iic t) = ENNReal.ofReal (∫ x in (0 : ℝ)..max 0 (min t 1), f x) :=
  withDensity_indicator01_Iic hf hf0 t

-- `max 0 (min t 1)` lies in `[0, 1]`.
private theorem clamp01_mem (t : ℝ) : max 0 (min t 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

-- The FGM copula with parameter `1`.
private def fgm (u v : ℝ) : ℝ := u * v * (1 + (1 - u) * (1 - v))

-- The law of the example: a mixture of two products of laws with densities on `[0, 1]`.
private noncomputable def fgmLaw : Measure (ℝ × ℝ) :=
  (lawOn01 fun x => 2 * (1 - x)).prod (lawOn01 fun x => 1 - x) +
    (lawOn01 fun x => 2 * x).prod (lawOn01 fun x => x)

-- Its mass on a rectangle.
private theorem fgmLaw_prod (A B : Set ℝ) :
    fgmLaw (A ×ˢ B) = lawOn01 (fun x => 2 * (1 - x)) A * lawOn01 (fun x => 1 - x) B +
      lawOn01 (fun x => 2 * x) A * lawOn01 (fun x => x) B := by
  rw [fgmLaw, add_apply, Measure.prod_prod, Measure.prod_prod]

-- The four densities on `[0, 1]` are continuous and nonnegative there.
private theorem fgmC1 : Continuous fun x : ℝ => 2 * (1 - x) := by fun_prop
private theorem fgmC2 : Continuous fun x : ℝ => 1 - x := by fun_prop
private theorem fgmC3 : Continuous fun x : ℝ => 2 * x := by fun_prop
private theorem fgmC4 : Continuous fun x : ℝ => x := by fun_prop
private theorem fgmN1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * (1 - x) := fun x hx => by linarith [hx.2]
private theorem fgmN2 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - x := fun x hx => by linarith [hx.2]
private theorem fgmN3 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 2 * x := fun x hx => by linarith [hx.1]
private theorem fgmN4 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x := fun _ hx => hx.1

-- The joint distribution function of `fgmLaw`, at clamped arguments.
private theorem fgmLaw_Iic_prod (t c : ℝ) :
    fgmLaw (Iic t ×ˢ Iic c) = ENNReal.ofReal (fgm (max 0 (min t 1)) (max 0 (min c 1))) := by
  have ha := clamp01_mem t
  have hb := clamp01_mem c
  set a := max 0 (min t 1)
  set b := max 0 (min c 1)
  rw [fgmLaw_prod, lawOn01_Iic fgmC1 fgmN1, lawOn01_Iic fgmC2 fgmN2, lawOn01_Iic fgmC3 fgmN3,
    lawOn01_Iic fgmC4 fgmN4, fgmIntegral_two_mul_one_sub, fgmIntegral_one_sub, fgmIntegral_two_mul,
    fgmIntegral_self, ← ENNReal.ofReal_mul (by nlinarith [ha.1, ha.2]),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by nlinarith [ha.1, ha.2]) (by nlinarith [hb.1, hb.2]))
      (by positivity)]
  congr 1
  simp only [fgm]
  ring

-- The total mass of `fgmLaw` is `1`.
private theorem fgmLaw_univ : fgmLaw univ = 1 := by
  rw [← univ_prod_univ, fgmLaw_prod, lawOn01_univ fgmC1 fgmN1, lawOn01_univ fgmC2 fgmN2,
    lawOn01_univ fgmC3 fgmN3, lawOn01_univ fgmC4 fgmN4, fgmIntegral_two_mul_one_sub,
    fgmIntegral_one_sub, fgmIntegral_two_mul,
    fgmIntegral_self, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- `fgmLaw` is a probability measure.
private instance : IsProbabilityMeasure fgmLaw := ⟨fgmLaw_univ⟩

-- The uniform law on `[0, 1]`, as a law with density.
private theorem lawOn01_one_Iic (t : ℝ) :
    lawOn01 (fun _ => 1) (Iic t) = ENNReal.ofReal (max 0 (min t 1)) := by
  rw [lawOn01_Iic continuous_const (fun _ _ => zero_le_one), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero]

-- The uniform law on `[0, 1]` is a probability measure.
private instance : IsProbabilityMeasure (lawOn01 fun _ => 1) := ⟨by
  rw [lawOn01_univ continuous_const (fun _ _ => zero_le_one), intervalIntegral.integral_const]
  norm_num⟩

-- Both margins of `fgmLaw` are uniform on `[0, 1]`.
private theorem fgmLaw_fst : fgmLaw.fst = lawOn01 fun _ => 1 := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have ha := clamp01_mem t
  rw [Measure.fst_apply measurableSet_Iic, ← prod_univ, fgmLaw_prod, lawOn01_one_Iic,
    lawOn01_Iic fgmC1 fgmN1, lawOn01_Iic fgmC3 fgmN3, lawOn01_univ fgmC2 fgmN2,
    lawOn01_univ fgmC4 fgmN4,
    fgmIntegral_two_mul_one_sub,
    fgmIntegral_one_sub, fgmIntegral_two_mul, fgmIntegral_self,
    ← ENNReal.ofReal_mul (by nlinarith [ha.1, ha.2]), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by nlinarith [ha.1, ha.2]) (by positivity)]
  congr 1
  ring

-- The second margin.
private theorem fgmLaw_snd : fgmLaw.snd = lawOn01 fun _ => 1 := by
  refine Measure.ext_of_Iic _ _ fun c => ?_
  have hb := clamp01_mem c
  rw [Measure.snd_apply measurableSet_Iic, ← univ_prod, fgmLaw_prod, lawOn01_one_Iic,
    lawOn01_Iic fgmC2 fgmN2, lawOn01_Iic fgmC4 fgmN4, lawOn01_univ fgmC1 fgmN1,
    lawOn01_univ fgmC3 fgmN3,
    fgmIntegral_two_mul_one_sub,
    fgmIntegral_one_sub, fgmIntegral_two_mul, fgmIntegral_self,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by nlinarith [hb.1, hb.2]) (by positivity)]
  congr 1
  ring

-- The distribution function of the uniform law.
private theorem cdf_lawOn01_one (t : ℝ) : cdf (lawOn01 fun _ => 1) t = max 0 (min t 1) := by
  rw [cdf_eq_real, measureReal_def, lawOn01_one_Iic, ENNReal.toReal_ofReal (clamp01_mem t).1]

-- The FGM copula is a copula.
private theorem isCopula_fgm : IsCopula fgm where
  zero_left _ _ := by simp [fgm]
  zero_right _ _ := by simp [fgm]
  one_left _ _ := by simp [fgm]
  one_right _ _ := by simp [fgm]
  two_increasing u₁ u₂ v₁ v₂ hu₁ hu₁₂ hu₂ hv₁ hv₁₂ hv₂ := by
    have key : fgm u₂ v₂ - fgm u₂ v₁ - fgm u₁ v₂ + fgm u₁ v₁ =
        (u₂ - u₁) * (v₂ - v₁) * (1 + (1 - u₁ - u₂) * (1 - v₁ - v₂)) := by
      simp only [fgm]
      ring
    have hA : 0 ≤ 1 + (1 - u₁ - u₂) * (1 - v₁ - v₂) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - u₁ - u₂)
          (by linarith : (0 : ℝ) ≤ 2 - v₁ - v₂),
        mul_nonneg (by linarith : (0 : ℝ) ≤ u₁ + u₂) (by linarith : (0 : ℝ) ≤ v₁ + v₂)]
    rw [key]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hA

-- The partial derivatives of the FGM copula.
private theorem hasDerivAt_fgm_left (u v : ℝ) :
    HasDerivAt (fun u' => fgm u' v) (v * (1 + (1 - v) * (1 - 2 * u))) u := by
  have h := ((hasDerivAt_id' u).mul_const v).mul
    ((hasDerivAt_const u (1 : ℝ)).add
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const (1 - v)))
  simp only [fgm]
  convert h using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

-- The second partial derivative.
private theorem hasDerivAt_fgm_right (u v : ℝ) :
    HasDerivAt (fun v' => fgm u v') (u * (1 + (1 - u) * (1 - 2 * v))) v := by
  have h := ((hasDerivAt_id' v).const_mul u).mul
    ((hasDerivAt_const v (1 : ℝ)).add
      (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).const_mul (1 - u)))
  simp only [fgm]
  convert h using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

-- `fgmLaw` has a density on `ℝ²`.
private theorem fgmLaw_ac : fgmLaw ≪ volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.AbsolutelyContinuous.add_left
    ((withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _))
    ((withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _))

-- The joint distribution function of `fgmLaw` is the FGM copula of its margins.
private theorem fgmLaw_copula (t c : ℝ) :
    fgmLaw.real (Iic t ×ˢ Iic c) = fgm (cdf fgmLaw.fst t) (cdf fgmLaw.snd c) := by
  have ha := clamp01_mem t
  have hb := clamp01_mem c
  rw [measureReal_def, fgmLaw_Iic_prod, fgmLaw_fst, fgmLaw_snd, cdf_lawOn01_one, cdf_lawOn01_one,
    ENNReal.toReal_ofReal]
  simp only [fgm]
  exact mul_nonneg (mul_nonneg ha.1 hb.1) (by nlinarith [ha.1, ha.2, hb.1, hb.2])

/-- **A dependent example: the Farlie–Gumbel–Morgenstern copula with parameter `1`.** Let `μ` be
the law `fgmLaw`, the mixture `Q₁ ⊗ R₁ + Q₂ ⊗ R₂` of products of laws on `[0, 1]` with densities
`2(1 - x)`, `1 - y`, `2x` and `y`, whose density on `[0, 1]²` is
`2(1 - x)(1 - y) + 2xy = 1 + (1 - 2x)(1 - 2y)`. It has a density on `ℝ²`, uniform margins and the
copula `𝒞(u, v) = u v (1 + (1 - u)(1 - v))`, whose partial derivatives are continuous; through
item 3 of `copula_dependent_censoring_observed_density`, with
`h_{C|T}(v | u) = v (1 + (1 - v)(1 - 2u))`, the observed-failure mass is
`P(Y ≤ 1/2, Δ = 1) = ∫_0^{1/2} (1 - 2y + 3y² - 2y³) dy = 11/32`. -/
example : jointCensoredObsLaw fgmLaw (Iic (1 / 2) ×ˢ {true}) = ENNReal.ofReal (11 / 32) := by
  have hpage := copula_dependent_censoring_observed_density fgmLaw
    (fT := (Icc (0 : ℝ) 1).indicator fun _ => 1) (fC := (Icc (0 : ℝ) 1).indicator fun _ => 1)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (measurable_const.indicator measurableSet_Icc) (measurable_const.indicator measurableSet_Icc)
    fgmLaw_fst fgmLaw_snd
  have hder₁ : ∀ u v : ℝ, deriv (fun u' => fgm u' v) u = v * (1 + (1 - v) * (1 - 2 * u)) :=
    fun u v => (hasDerivAt_fgm_left u v).deriv
  have hder₂ : ∀ u v : ℝ, deriv (fun v' => fgm u v') v = u * (1 + (1 - u) * (1 - 2 * v)) :=
    fun u v => (hasDerivAt_fgm_right u v).deriv
  have h := (hpage.2.2.1 fgmLaw_ac fgm isCopula_fgm fgmLaw_copula
    (fun u _ v _ => (hasDerivAt_fgm_left u v).differentiableAt)
    (fun u _ v _ => (hasDerivAt_fgm_right u v).differentiableAt)
    (by simp only [hder₁]; fun_prop) (by simp only [hder₂]; fun_prop)).2.2.2.2.1 (Iic (1 / 2))
    measurableSet_Iic
  rw [h, fgmLaw_fst, fgmLaw_snd]
  have hpt : ∀ y, ENNReal.ofReal ((1 - deriv (fun u => fgm u (cdf (lawOn01 fun _ => 1) y))
      (cdf (lawOn01 fun _ => 1) y)) * (Icc (0 : ℝ) 1).indicator (fun _ => 1) y) =
      ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator
        (fun y => 1 - 2 * y + 3 * y ^ 2 - 2 * y ^ 3) y) := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy, indicator_of_mem hy, hder₁, cdf_lawOn01_one,
        max_eq_right (le_min hy.1 zero_le_one), min_eq_left hy.2]
      congr 1
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  simp_rw [hpt]
  rw [← withDensity_apply _ measurableSet_Iic, withDensity_indicator01_Iic (by fun_prop) ?_,
    show max (0 : ℝ) (min (1 / 2) 1) = 1 / 2 by norm_num]
  · congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => y - y ^ 2 + y ^ 3 - y ^ 4 / 2) (fun x _ => ?_)
      ((by fun_prop : Continuous fun y : ℝ => 1 - 2 * y + 3 * y ^ 2 - 2 * y ^ 3).intervalIntegrable
        _ _)]
    · norm_num
    · convert ((((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).add (hasDerivAt_pow 3 x)).sub
        ((hasDerivAt_pow 4 x).div_const 2)) using 1
      push_cast
      ring
  · intro y hy
    nlinarith [mul_nonneg (sub_nonneg.2 hy.2) (by nlinarith [sq_nonneg (y - 1 / 4)] :
      (0 : ℝ) ≤ 1 - y + 2 * y ^ 2)]

/-- **The same mass under independence.** For two independent uniform times on `[0, 1]`, item 5
of `copula_dependent_censoring_observed_density` gives
`P(Y ≤ 1/2, Δ = 1) = ∫_0^{1/2} (1 - y) dy = 3/8`, not the `11/32` of the dependent example. -/
example : jointCensoredObsLaw ((lawOn01 fun _ => 1).prod (lawOn01 fun _ => 1))
    (Iic (1 / 2) ×ˢ {true}) = ENNReal.ofReal (3 / 8) := by
  set U := lawOn01 fun _ => 1
  have hfst : (U.prod U).fst = U := Measure.fst_prod
  have hsnd : (U.prod U).snd = U := Measure.snd_prod
  have hpage := copula_dependent_censoring_observed_density (U.prod U)
    (fT := (Icc (0 : ℝ) 1).indicator fun _ => 1) (fC := (Icc (0 : ℝ) 1).indicator fun _ => 1)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (measurable_const.indicator measurableSet_Icc) (measurable_const.indicator measurableSet_Icc)
    hfst hsnd
  rw [(hpage.2.2.2.2 (by rw [hfst, hsnd])).2.1 _ measurableSet_Iic, hsnd]
  have hpt : ∀ y, ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun _ => 1) y * (1 - cdf U y)) =
      ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun y => 1 - y) y) := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy, indicator_of_mem hy, cdf_lawOn01_one,
        max_eq_right (le_min hy.1 zero_le_one), min_eq_left hy.2, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  simp_rw [hpt]
  rw [← withDensity_apply _ measurableSet_Iic, withDensity_indicator01_Iic fgmC2 fgmN2,
    show max (0 : ℝ) (min (1 / 2) 1) = 1 / 2 by norm_num, fgmIntegral_one_sub]
  norm_num

end MathlibExtTest.Probability.Statistics.Survival.CopulaCensoring
