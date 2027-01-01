/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Basic.Real.Sign
public import MathlibExt.Probability.Distributions.GaussianErf
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The T1 approximation for a fixed rooted species tree

The statistic counts the squared transverse coordinate and, only on the negative
half-plane, the squared axial coordinate. The latter half-plane contributes the
angular integral in the density. The law at zero shift is an equal mixture of
two chi-square laws. At large shift only the transverse term survives in the limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section
namespace Domains.Biology.Phylogenetics.SpeciesTree

/-- An independent sample of `n` rooted gene trees on three taxa. The three values of
`Fin 3` denote `c|ab`, `b|ca` and `a|bc`, in that order. For the species tree `c|ab`
with internal branch length `t`, the first topology has probability `1 - 2 exp(-t)/3`
and each other topology has probability `exp(-t)/3`. -/
def IsTreeSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (t : ℝ)
    (X : Fin n → Ω → Fin 3) : Prop :=
  0 ≤ t ∧ IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
    ∀ i j, P.real {ω | X i ω = j} = if j = 0 then 1 - 2 / 3 * exp (-t) else exp (-t) / 3

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent in
/-- Every sample coordinate has the coalescent probabilities for the tree `((0, 1), 2)`.
The three cherries correspond to the cases of `geneTreeProb_triple_matching`,
`geneTreeProb_triple_cherry_02` and `geneTreeProb_triple_cherry_12`. -/
theorem IsTreeSample.prob_eq_geneTreeProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {t : ℝ} {X : Fin n → Ω → Fin 3} (hX : IsTreeSample P n t X)
    (i : Fin n) (j : Fin 3) :
    P.real {ω | X i ω = j} =
      geneTreeProb (triple t) (· = tripleTree (![{0, 1}, {0, 2}, {1, 2}] j)) := by
  rw [hX.2.2.2.2 i j]
  fin_cases j
  · exact (geneTreeProb_triple_matching t).symm
  · exact (by ring : exp (-t) / 3 = 1 / 3 * exp (-t)).trans
      (geneTreeProb_triple_cherry_02 t).symm
  · exact (by ring : exp (-t) / 3 = 1 / 3 * exp (-t)).trans
      (geneTreeProb_triple_cherry_12 t).symm

/-- Mean of the shifted Gaussian coordinate at sample size `n` and `φ = exp (-t)`. -/
def normalMean (n : ℕ) (φ : ℝ) : ℝ := √(2 * n : ℝ) * (1 - φ) / √(φ * (3 - 2 * φ))

/-- The T1 approximation as a function of the standard and shifted Gaussian coordinates. -/
def t1Statistic (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + 1 / 2 * (1 - Real.sign p.2) * p.2 ^ 2

/-- Law of the T1 approximation when the second coordinate has mean `μ`. -/
def t1Law (μ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal μ 1)).map t1Statistic

/-- The modified Struve function `M₀` in its integral representation. -/
def modifiedStruveZero (x : ℝ) : ℝ :=
  -(2 / π) * ∫ θ in (0 : ℝ)..π / 2, exp (-x * cos θ)

/-- Density of the T1 approximation on the positive half-line. -/
def t1Density (μ z : ℝ) : ℝ :=
  1 / 4 * exp (-z / 2) *
    (√(2 / (π * z)) * (1 + erf (μ / √2)) - exp (-μ ^ 2 / 2) * modifiedStruveZero (μ * √z))

private lemma statistic_eq (p : ℝ × ℝ) :
    t1Statistic p = if p.2 < 0 then p.1 ^ 2 + p.2 ^ 2 else p.1 ^ 2 := by
  rcases lt_trichotomy p.2 0 with h | h | h
  · rw [t1Statistic, sign_of_neg h, ite_eq_left h]
    ring
  · simp [t1Statistic, h]
  · simp [t1Statistic, sign_of_pos h, h.not_gt]

private lemma measurable_statistic : Measurable t1Statistic := by
  simp_rw [funext statistic_eq]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (by fun_prop) (by fun_prop)

private def quarter (x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, exp (-x * cos θ)

private lemma quarter_nonneg (x : ℝ) : 0 ≤ quarter x :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => (exp_pos _).le

private lemma angle (x : ℝ) :
    ∫⁻ θ in Ioo (-π) 0, ENNReal.ofReal (exp (x * sin θ)) =
      ENNReal.ofReal (2 * quarter x) := by
  have hc : Continuous (fun θ => exp (x * sin θ)) := by fun_prop
  have he : Continuous (fun θ => exp (-x * cos θ)) := by fun_prop
  have h := intervalIntegral.integral_comp_sub_right
    (a := -(π / 2)) (b := π / 2) (fun θ => exp (x * sin θ)) (π / 2)
  simp only [sin_sub_pi_div_two, mul_neg, ← neg_mul, sub_self,
    show -(π / 2) - π / 2 = -π by ring] at h
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2)
    (fun θ => exp (-x * cos θ))
  simp only [cos_neg, neg_zero] at hn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => (exp_pos _).le),
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr pi_pos.le), ← h,
    ← intervalIntegral.integral_add_adjacent_intervals
      (he.intervalIntegrable _ 0) (he.intervalIntegrable 0 _), ← hn, two_mul]
  rfl

private lemma square_subst (f : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioi 0, f z =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (2 * r) * f (r ^ 2) := by
  have hi : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos (show 0 < r from hr)
    · intro hz
      exact ⟨√z, sqrt_pos.mpr hz, sq_sqrt (le_of_lt hz)⟩
  conv_lhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun r => 2 * r)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [abs_of_pos (mul_pos two_pos hr)]
  · intro r _
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi 0)
  · intro r hr s hs e
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).mp e

private def weight (μ z : ℝ) := exp (-z / 2) * exp (-μ ^ 2 / 2) / (2 * π)

private lemma polar_pdf (μ r θ : ℝ) :
    gaussianPDF 0 1 (r * cos θ) * gaussianPDF μ 1 (r * sin θ) =
      ENNReal.ofReal (weight μ (r ^ 2) * exp (μ * r * sin θ)) := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_mul_mul_comm, ← exp_add, ← mul_inv, mul_self_sqrt (by positivity), weight,
    div_eq_inv_mul _ (2 * π), mul_assoc (2 * π)⁻¹, ← exp_add, ← exp_add]
  congr 2
  linear_combination (-(r ^ 2) / 2) * cos_sq_add_sin_sq θ

private def lower (g : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  if p.2 < 0 then g (p.1 ^ 2 + p.2 ^ 2) else 0

private lemma measurable_lower {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (lower g) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (hg.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2))) measurable_const

private def lowerDensity (μ z : ℝ) := weight μ z * quarter (μ * √z)

private lemma lower_nonneg (μ z : ℝ) : 0 ≤ lowerDensity μ z :=
  mul_nonneg (by unfold weight; positivity) (quarter_nonneg _)

private lemma polar_inner (μ : ℝ) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
      (gaussianPDF 0 1 (r * cos θ) * gaussianPDF μ 1 (r * sin θ) *
        lower g (r * cos θ, r * sin θ)) =
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (lowerDensity μ (r ^ 2)) * g (r ^ 2)) := by
  let f := fun θ : ℝ => ENNReal.ofReal (exp (μ * r * sin θ))
  have hw : 0 ≤ weight μ (r ^ 2) := by unfold weight; positivity
  calc
    _ = ∫⁻ θ in Ioo (-π) π, (Ioo (-π) 0).indicator
        (fun θ => ENNReal.ofReal r * (ENNReal.ofReal (weight μ (r ^ 2)) *
          (f θ * g (r ^ 2)))) θ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      by_cases hn : θ < 0
      · rw [indicator_of_mem (show θ ∈ Ioo (-π) 0 from ⟨hθ.1, hn⟩),
          polar_pdf, ENNReal.ofReal_mul hw]
        have hneg := mul_neg_of_pos_of_neg hr (sin_neg_of_neg_of_neg_pi_lt hn hθ.1)
        have hid : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
        simp only [lower, ite_eq_left hneg, hid, f, mul_assoc]
      · have hp := mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (le_of_not_gt hn) hθ.2.le)
        rw [indicator_of_notMem (show θ ∉ Ioo (-π) 0 from fun h => hn h.2)]
        simp [lower, not_lt.mpr hp]
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right pi_pos.le),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const _ (by unfold f; fun_prop : Measurable f)]
      unfold f lowerDensity
      rw [angle, sqrt_sq hr.le, ENNReal.ofReal_mul hw, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      ac_rfl

private lemma lower_integral (μ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, lower g p ∂(gaussianReal 0 1).prod (gaussianReal μ 1) =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (lowerDensity μ z) * g z := by
  have hd : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF μ 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF μ 1).comp measurable_snd)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero μ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF μ 1),
    ← Measure.volume_eq_prod, lintegral_withDensity_eq_lintegral_mul _ hd (measurable_lower hg),
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod]
  · conv_rhs => rw [square_subst]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    exact polar_inner μ hr g
  · exact (measurable_fst.ennreal_ofReal.smul
      ((hd.mul (measurable_lower hg)).comp continuous_polarCoord_symm.measurable)).aemeasurable

private def upper (g : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  (Ici (0 : ℝ)).indicator (fun _ => g (p.1 ^ 2)) p.2

private lemma upper_integral (μ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, upper g p ∂(gaussianReal 0 1).prod (gaussianReal μ 1) =
      gaussianReal μ 1 (Ici 0) * ∫⁻ z, g z ∂chiSquareMeasure 1 := by
  have hu : Measurable (upper g) := by
    unfold upper
    simp_rw [indicator, mem_Ici]
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (hg.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 ^ 2))) measurable_const
  rw [lintegral_prod _ hu.aemeasurable, ← gaussianReal_map_sq, lintegral_map hg (by fun_prop),
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun x => ?_
  simp [upper, lintegral_indicator measurableSet_Ici, mul_comm]

private lemma law_split (μ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    t1Law μ s = gaussianReal μ 1 (Ici 0) * chiSquareMeasure 1 s +
      ∫⁻ p, lower (s.indicator 1) p ∂(gaussianReal 0 1).prod (gaussianReal μ 1) := by
  have hg : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [t1Law, ← lintegral_indicator_one hs, lintegral_map hg measurable_statistic,
    ← lintegral_indicator_one (μ := chiSquareMeasure 1) hs, ← upper_integral μ hg,
    ← lintegral_add_right _ (measurable_lower hg)]
  refine lintegral_congr fun p => ?_
  rw [statistic_eq]
  by_cases hn : p.2 < 0
  · simp [lower, upper, hn, hn.not_ge]
  · simp [lower, upper, hn, le_of_not_gt hn]

private lemma law_apply (μ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    t1Law μ s = gaussianReal μ 1 (Ici 0) * chiSquareMeasure 1 s +
      ∫⁻ z in s, ENNReal.ofReal (lowerDensity μ z) ∂volume.restrict (Ioi 0) := by
  rw [law_split μ hs, lower_integral μ (measurable_one.indicator hs),
    ← lintegral_indicator hs]
  congr 1
  refine lintegral_congr fun z => ?_
  by_cases h : z ∈ s <;> simp [h]

private lemma chi_apply (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    chiSquareMeasure k s =
      ∫⁻ z in s, gammaPDF (k / 2) (1 / 2) z ∂volume.restrict (Ioi 0) := by
  rw [chiSquareMeasure, gammaMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs,
    inter_comm, ← Measure.restrict_restrict measurableSet_Ioi,
    Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact (setLIntegral_eq_of_support_subset fun x hx =>
    le_of_not_gt fun hn => hx (gammaPDF_of_neg hn)).symm

private lemma tail (μ : ℝ) :
    gaussianReal μ 1 (Ici 0) = ENNReal.ofReal ((1 + erf (μ / √2)) / 2) := by
  have h := gaussianReal_real_Ici_eq_erf μ μ one_ne_zero
  simp only [sub_self, NNReal.coe_one, mul_one] at h
  rw [← h, ofReal_measureReal]

private lemma density_eq (μ : ℝ) {z : ℝ} (hz : 0 < z) :
    t1Density μ z =
      (1 + erf (μ / √2)) / 2 * gammaPDFReal (1 / 2) (1 / 2) z + lowerDensity μ z := by
  have hc : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = √2 / 2 := by
    rw [← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, div_eq_div_iff (by positivity)
      (by norm_num), mul_self_sqrt (by norm_num), one_mul]
  rw [t1Density, gammaPDFReal, ite_eq_left hz.le, hc, Gamma_one_half_eq,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hz.le, ← sqrt_eq_rpow,
    sqrt_div (by norm_num), sqrt_mul pi_pos.le, show -(1 / 2 * z) = -z / 2 by ring]
  change _ * (_ - _ * (-(2 / π) * quarter (μ * √z))) =
    _ + weight μ z * quarter (μ * √z)
  unfold weight
  ring

private lemma tail_nonneg (μ : ℝ) : 0 ≤ (1 + erf (μ / √2)) / 2 := by
  linarith [(erf_mem_Icc (μ / √2)).1]

/-- The formula for the T1 density is nonnegative at every positive argument. -/
theorem t1Density_nonneg (μ : ℝ) {z : ℝ} (hz : 0 < z) : 0 ≤ t1Density μ z := by
  rw [density_eq μ hz]
  exact add_nonneg (mul_nonneg (tail_nonneg μ)
    (gammaPDFReal_pos (by norm_num) (by norm_num) hz).le) (lower_nonneg μ z)

/-- For every real shift, the T1 law has the stated density on the positive half-line
and gives zero mass to its complement. -/
theorem t1Law_eq (μ : ℝ) :
    t1Law μ = (volume.restrict (Ioi 0)).withDensity (fun z => ENNReal.ofReal (t1Density μ z)) := by
  ext s hs
  rw [law_apply μ hs, chi_apply 1 hs, tail, withDensity_apply _ hs, Nat.cast_one,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun z => ENNReal.ofReal ((1 + erf (μ / √2)) / 2) *
      gammaPDF (1 / 2) (1 / 2) z)
      (measurable_const.mul (measurable_gammaPDFReal _ _).ennreal_ofReal)]
  rw [Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun z hz => ?_
  have hp : 0 < z := hz.2
  have hg := gammaPDFReal_pos (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) hp
  rw [density_eq μ hp, ENNReal.ofReal_add (mul_nonneg (tail_nonneg _) hg.le)
    (lower_nonneg _ _), ENNReal.ofReal_mul (tail_nonneg _)]
  rfl

private lemma lower_zero {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (lowerDensity 0 z) =
      ENNReal.ofReal (1 / 2) * gammaPDF (2 / 2) (1 / 2) z := by
  rw [gammaPDF_of_nonneg hz.le, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [lowerDensity, weight, quarter, zero_mul, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0), rpow_one, Gamma_one,
    div_one, sub_self, rpow_zero]
  rw [show -(1 / 2 * z) = -z / 2 by ring]
  field_simp

/-- At `φ = 1` the shift is zero for every sample size. The T1 law then chooses
the chi-square laws with one and two degrees of freedom with equal probability. -/
theorem t1Law_boundary (n : ℕ) :
    t1Law (normalMean n 1) =
      ENNReal.ofReal (1 / 2) • chiSquareMeasure 1 +
        ENNReal.ofReal (1 / 2) • chiSquareMeasure 2 := by
  have hμ : normalMean n 1 = 0 := by simp [normalMean]
  ext s hs
  rw [hμ, law_apply 0 hs, tail, zero_div, erf_zero, add_zero, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, chi_apply 2 hs,
    Nat.cast_ofNat, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.restrict_restrict hs]
  exact congrArg (_ + ·) (setLIntegral_congr_fun (hs.inter measurableSet_Ioi)
    fun _ h => lower_zero h.2)

private lemma lower_le (μ : ℝ) (s : Set ℝ) :
    ∫⁻ p, lower (s.indicator 1) p ∂(gaussianReal 0 1).prod (gaussianReal μ 1) ≤
      1 - gaussianReal μ 1 (Ici 0) := by
  let A : Set (ℝ × ℝ) := univ ×ˢ (Ici 0)ᶜ
  have hA : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Ici.compl
  calc
    _ ≤ ∫⁻ p, A.indicator 1 p ∂(gaussianReal 0 1).prod (gaussianReal μ 1) := by
      refine lintegral_mono fun p => ?_
      by_cases hn : p.2 < 0
      · rw [indicator_of_mem (show p ∈ A from ⟨mem_univ _, hn.not_ge⟩)]
        simp only [lower, ite_eq_left hn]
        exact indicator_le_self _ _ _
      · simp [lower, hn]
    _ = _ := by
      rw [lintegral_indicator_one hA, Measure.prod_prod, measure_compl measurableSet_Ici
        (measure_ne_top _ _), measure_univ, measure_univ, one_mul]

/-- As the shift tends to infinity, the probability of every measurable event under
the T1 law converges to its probability under the one-degree chi-square law. -/
theorem t1Law_tendsto {s : Set ℝ} (hs : MeasurableSet s) :
    Tendsto (fun μ => t1Law μ s) atTop (𝓝 (chiSquareMeasure 1 s)) := by
  have hp : Tendsto (fun μ => gaussianReal μ 1 (Ici 0)) atTop (𝓝 1) := by
    simp_rw [tail]
    have he : Tendsto (fun μ : ℝ => erf (μ / √2)) atTop (𝓝 1) :=
      tendsto_erf_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < √2))
    have h := ENNReal.tendsto_ofReal ((he.const_add 1).div_const 2)
    norm_num at h
    exact h
  have h₁ := ENNReal.Tendsto.mul_const (b := chiSquareMeasure 1 s) hp (Or.inl one_ne_zero)
  rw [one_mul] at h₁
  have h₀ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) hp (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h₀
  have h₂ := h₁.add h₀
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun μ => ?_) (fun μ => ?_)
  · rw [law_split μ hs]
    exact le_self_add
  · rw [law_split μ hs]
    exact add_le_add_right (lower_le μ s) _

private lemma discount_mem {t : ℝ} (ht : 0 ≤ t) : exp (-t) ∈ Ioc 0 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

/-- At positive sample size the Gaussian mean diverges as the internal branch grows. -/
theorem normalMean_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t => normalMean n (exp (-t))) atTop atTop := by
  have h := tendsto_exp_neg_atTop_nhds_zero
  have h₁ := (h.const_sub 1).const_mul (√(2 * n : ℝ))
  have h₂ := (h.mul ((h.const_mul 2).const_sub 3)).sqrt
  simp only [sub_zero, mul_one, mul_zero, zero_mul, sqrt_zero] at h₁ h₂
  have h₃ : Tendsto (fun t : ℝ => √(exp (-t) * (3 - 2 * exp (-t)))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h₂, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨hp, hb⟩ := discount_mem ht
    exact sqrt_pos.mpr (mul_pos hp (by linarith))
  simp only [normalMean, div_eq_mul_inv]
  exact h₁.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp h₃)

/-- The T1 density is measurable as a function of the argument at each fixed shift. -/
theorem measurable_t1Density (μ : ℝ) : Measurable (t1Density μ) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => exp (-p.1 * cos p.2)) :=
    (by fun_prop : Continuous (fun p : ℝ × ℝ => exp (-p.1 * cos p.2))).stronglyMeasurable
  have hm : Measurable modifiedStruveZero := by
    unfold modifiedStruveZero
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
    exact measurable_const.mul (hf.integral_prod_right'.measurable)
  unfold t1Density
  fun_prop

/-- For a sample of independent rooted gene trees at the T1 true point, the discount
lies in `(0, 1]`. For independent unit-variance normals with means zero and
`normalMean n (exp (-t))`, the T1 approximation has density `t1Density` on `(0, ∞)`.
The sample determines the setting and the shift. Its realization does not enter the
Gaussian statistic.

Source: Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near
singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193,
<https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next;
locators there refer to the arXiv version. (not read; unverified)

Source: Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near
singularities and boundaries", arXiv (2018). Examples (Models T1 and T3), Section 5,
Proposition 5.2. <https://doi.org/10.48550/arXiv.1806.08458> (not read; unverified) -/
theorem t1_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {t : ℝ} {X : Fin n → Ω → Fin 3} (hX : IsTreeSample P n t X)
    {Z Y : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q)
    (hY : HasLaw Y (gaussianReal (normalMean n (exp (-t))) 1) Q) (h : IndepFun Z Y Q) :
    exp (-t) ∈ Ioc 0 1 ∧ HasLaw (fun ω => t1Statistic (Z ω, Y ω))
      ((volume.restrict (Ioi 0)).withDensity
        (fun z => ENNReal.ofReal (t1Density (normalMean n (exp (-t))) z))) Q := by
  refine ⟨discount_mem hX.1, ?_⟩
  rw [← t1Law_eq]
  exact HasLaw.comp (Y := t1Statistic) ⟨measurable_statistic.aemeasurable, rfl⟩
    (h.hasLaw_prod hZ hY)

end Domains.Biology.Phylogenetics.SpeciesTree
