/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Effect-size prior calibrated by the proportion of variance explained
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace WantedExt.Biology.PVECalibratedEffectSizePriorWanted

@[expose] public section

/-- Empirical variance of a centered covariate, with divisor equal to the sample size. -/
noncomputable def covariateVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : ℝ :=
  (∑ i, X i j ^ 2) / n

/-- Total empirical variance of the included covariates. -/
noncomputable def includedVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Fin p → Bool) : ℝ :=
  ∑ j, if γ j then covariateVariance X j else 0

/-- Variance of the genetic predictor relative to the residual variance. -/
noncomputable def relativeGeneticVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ) (τ : ℝ) : ℝ :=
  (∑ i, (X.mulVec β i) ^ 2) / n * τ

/-- Proportion of variance explained by the genetic predictor. -/
noncomputable def proportionVarianceExplained {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (τ : ℝ) : ℝ :=
  relativeGeneticVariance X β τ / (1 + relativeGeneticVariance X β τ)

/-- The effect-scale variance calibrated by a value $h$ of the variance-ratio proxy: $h/(1-h)$
divided by the included variance $S$ (`includedVariance X γ`), with real division (so the value is
$0$ when $h = 1$ or $S = 0$). -/
noncomputable def calibratedEffectVariance {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Fin p → Bool) (h : ℝ) : ℝ :=
  h / (1 - h) / includedVariance X γ

/-- The function $z \mapsto (1 + z)^{-2}$ for $z > 0$, and $0$ otherwise. That it is the density of
$h/(1-h)$ for $h$ uniform on $(0, 1)$ is stated by `pve_calibrated_effect_size_prior`, not
proved here. -/
noncomputable def uniformOddsDensity (z : ℝ) : ℝ≥0∞ :=
  if 0 < z then ENNReal.ofReal ((1 + z) ^ 2)⁻¹ else 0

end

-- For one design row, independence makes the variance of its predictor a sum of squares.
private lemma row_second_moment {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin p → Ω → ℝ} {v : Fin p → ℝ≥0}
    (hind : iIndepFun B P) (hlaw : ∀ j, HasLaw (B j) (gaussianReal 0 (v j)) P)
    (x : Fin p → ℝ) :
    Integrable (fun ω => (∑ j, x j * B j ω) ^ 2) P ∧
      (∫ ω, (∑ j, x j * B j ω) ^ 2 ∂P) = ∑ j, x j ^ 2 * (v j : ℝ) := by
  let Y (j : Fin p) (ω : Ω) := x j * B j ω
  have hY (j) : MemLp (Y j) 2 P :=
    ((hlaw j).memLp (memLp_id_gaussianReal 2)).const_mul _
  have hsum := memLp_finsetSum Finset.univ (fun j _ => hY j)
  refine ⟨hsum.integrable_sq, ?_⟩
  have hmean : (∫ ω, ∑ j, Y j ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hY j).integrable one_le_two)]
    simp [Y, integral_const_mul, (hlaw _).integral_eq, integral_id_gaussianReal]
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin p)))
      (fun i j => IndepFun (Y i) (Y j) P) := fun i _ j _ hij =>
    (hind.indepFun hij).comp (measurable_const_mul (x i)) (measurable_const_mul (x j))
  have hvar := IndepFun.variance_sum (fun j _ => hY j) hpair
  have heq : (∑ j, Y j) = fun ω => ∑ j, Y j ω := by ext; simp
  rw [heq, variance_eq_integral hsum.aemeasurable] at hvar
  simpa only [hmean, sub_zero, Y, variance_const_mul, (hlaw _).variance_eq,
    variance_id_gaussianReal] using hvar

-- Summing the row moments leaves each included column's empirical variance.
private lemma predictor_moment {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Fin p → Bool) {τ : ℝ} (hτ : 0 < τ) (σa : ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : Ω → Fin p → ℝ} (hind : iIndepFun (fun j ω => β ω j) P)
    (hlaw : ∀ j, HasLaw (fun ω => β ω j)
      (if γ j then gaussianReal 0 (Real.toNNReal ((σa : ℝ) ^ 2 / τ)) else Measure.dirac 0) P) :
    Integrable (fun ω => relativeGeneticVariance X (β ω) τ) P ∧
      (∫ ω, relativeGeneticVariance X (β ω) τ ∂P) = (σa : ℝ) ^ 2 * includedVariance X γ := by
  let v (j : Fin p) := if γ j then Real.toNNReal ((σa : ℝ) ^ 2 / τ) else 0
  have hgauss (j) : HasLaw (fun ω => β ω j) (gaussianReal 0 (v j)) P := by
    cases hj : γ j <;> simpa [v, hj, gaussianReal_zero_var] using hlaw j
  have hrow := fun i => row_second_moment hind hgauss (X i)
  refine ⟨((integrable_finsetSum _ (fun i _ => (hrow i).1)).div_const n).mul_const τ, ?_⟩
  simp only [relativeGeneticVariance, Matrix.mulVec, dotProduct]
  rw [integral_mul_const, integral_div, integral_finsetSum _ (fun i _ => (hrow i).1)]
  simp only [(hrow _).2]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul, includedVariance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  cases hj : γ j <;> simp [v, hj, covariateVariance, Real.toNNReal_of_nonneg
    (div_nonneg (sq_nonneg (σa : ℝ)) hτ.le)]
  field_simp [hτ.ne']

-- Conditioning on a positive-mass model fiber leaves the independent parameter's law unchanged.
private lemma law_on_fiber {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H : Ω → ℝ} {G : Ω → A} {ν : Measure ℝ} (hH : HasLaw H ν Q) (hG : Measurable G)
    (hind : IndepFun H G Q) {g : A} (hpos : 0 < Q (G ⁻¹' {g})) :
    HasLaw H ν (cond Q (G ⁻¹' {g})) := by
  have hs := hG (measurableSet_singleton g)
  have hm : AEMeasurable H (cond Q (G ⁻¹' {g})) :=
    hH.aemeasurable.mono_ac cond_absolutelyContinuous
  refine ⟨hm, ?_⟩
  rw [← hH.map_eq]
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.map_apply_of_aemeasurable hH.aemeasurable ht,
    cond_apply hs, hind.symm.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton g) ht,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]

-- The inverse odds map identifies positive odds in s with uniform parameters whose odds lie in s.
private lemma inverse_odds_image (s : Set ℝ) :
    (fun z : ℝ => z / (1 + z)) '' (Set.Ioi 0 ∩ s) =
      Set.Ioo 0 1 ∩ (fun h : ℝ => h / (1 - h)) ⁻¹' s := by
  ext h
  constructor
  · rintro ⟨z, ⟨hz : 0 < z, hzs⟩, rfl⟩
    have hd : 0 < 1 + z := by linarith
    have hlt : z / (1 + z) < 1 := (div_lt_one hd).2 (by linarith)
    refine ⟨⟨div_pos hz hd, hlt⟩, ?_⟩
    change z / (1 + z) / (1 - z / (1 + z)) ∈ s
    rwa [show z / (1 + z) / (1 - z / (1 + z)) = z by field_simp [hd.ne']; ring]
  · rintro ⟨⟨h0, h1⟩, hs⟩
    refine ⟨h / (1 - h), ⟨div_pos h0 (sub_pos.mpr h1), hs⟩, ?_⟩
    field_simp [(sub_pos.mpr h1).ne']
    ring

-- The Jacobian of the inverse odds map is the density on the positive half-line.
private lemma uniform_odds_law {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {H : Ω → ℝ}
    (hH : pdf.IsUniform H (Set.Ioo 0 1) Q volume) :
    HasLaw (fun ω => H ω / (1 - H ω)) (volume.withDensity uniformOddsDensity) Q := by
  have hm : Measurable (fun h : ℝ => h / (1 - h)) := by fun_prop
  have hcomp : AEMeasurable (fun ω => H ω / (1 - H ω)) Q := hm.comp_aemeasurable hH.aemeasurable
  refine ⟨hcomp, ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hcomp hs]
  change Q (H ⁻¹' ((fun h : ℝ => h / (1 - h)) ⁻¹' s)) = _
  rw [hH.measure_preimage (hm hs), Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, div_one,
    ← inverse_odds_image, withDensity_apply _ hs]
  have hd : uniformOddsDensity = (Set.Ioi (0 : ℝ)).indicator
      (fun z => ENNReal.ofReal ((1 + z) ^ 2)⁻¹) := by
    ext z
    by_cases hz : 0 < z <;> simp [uniformOddsDensity, Set.indicator, hz]
  rw [hd, setLIntegral_indicator measurableSet_Ioi]
  symm
  apply lintegral_deriv_eq_volume_image_of_monotoneOn (measurableSet_Ioi.inter hs)
  · intro z hz
    have hz' : 0 < z := hz.1
    have h := (hasDerivAt_id z).div ((hasDerivAt_id z).const_add 1) (by dsimp; positivity)
    simpa [Pi.div_def, id_def, one_div] using h.hasDerivWithinAt (s := Set.Ioi 0 ∩ s)
  · intro x hx y hy hxy
    have hx' : 0 < x := hx.1
    have hy' : 0 < y := hy.1
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

-- Above a nonnegative threshold t the preimage is the upper interval (t/(1+t), 1).
private lemma odds_survival {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {H : Ω → ℝ}
    (hH : pdf.IsUniform H (Set.Ioo 0 1) Q volume) (t : ℝ) (ht : 0 ≤ t) :
    Q {ω | t < H ω / (1 - H ω)} = ENNReal.ofReal ((1 + t)⁻¹) := by
  have hd : 0 < 1 + t := by linarith
  let s := {h : ℝ | t < h / (1 - h)}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have hpre : Set.Ioo 0 1 ∩ s = Set.Ioo (t / (1 + t)) 1 := by
    ext h
    change ((0 < h ∧ h < 1) ∧ t < h / (1 - h)) ↔ t / (1 + t) < h ∧ h < 1
    constructor
    · rintro ⟨⟨_, h1⟩, hgt⟩
      rw [lt_div_iff₀ (sub_pos.mpr h1)] at hgt
      exact ⟨(div_lt_iff₀ hd).2 (by linarith), h1⟩
    · rintro ⟨hgt, h1⟩
      refine ⟨⟨lt_of_le_of_lt (div_nonneg ht hd.le) hgt, h1⟩, (lt_div_iff₀ (sub_pos.mpr h1)).2 ?_⟩
      rw [div_lt_iff₀ hd] at hgt
      linarith
  change Q (H ⁻¹' s) = _
  rw [hH.measure_preimage hs, hpre, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, div_one]
  congr 1
  field_simp
  ring

-- Layer cake turns the first moment into the divergent integral of the shifted reciprocal.
private lemma odds_mean_infinite {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {Z : Ω → ℝ}
    (hZ : AEMeasurable Z Q) (hpos : 0 ≤ᵐ[Q] Z)
    (htail : ∀ t : ℝ, 0 ≤ t → Q {ω | t < Z ω} = ENNReal.ofReal ((1 + t)⁻¹)) :
    (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) = ∞ := by
  rw [lintegral_eq_lintegral_meas_lt Q hpos hZ,
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => htail t ht.le)]
  by_contra hfin
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ (1 + t)⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity
  have hint : IntegrableOn (fun t : ℝ => (1 + t)⁻¹) (Set.Ioi 0) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 hfin)⟩
  apply not_integrableOn_Ioi_inv (a := 1)
  apply ((measurePreserving_add_left volume (1 : ℝ)).integrableOn_comp_preimage
    (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding).1
  simpa only [Function.comp_def, Set.preimage_const_add_Ioi, sub_self] using hint

-- For centered columns, the squared predictor in the definition is its squared deviation
-- from the sample mean: centering the fitted values does not change the relative variance.
private lemma relativeGeneticVariance_eq_centered {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hc : ∀ j, ∑ i, X i j = 0) (b : Fin p → ℝ) (τ : ℝ) :
    relativeGeneticVariance X b τ =
      (∑ i, (X.mulVec b i - (∑ k, X.mulVec b k) / n) ^ 2) / n * τ := by
  have hsum : ∑ i, X.mulVec b i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hc]
  simp [relativeGeneticVariance, hsum]

-- Solving the variance-ratio equation also gives its inverse on positive model variance.
private lemma calibration_iff {a S h : ℝ} (ha : 0 ≤ a) (hS : 0 < S) (hh : h < 1) :
    a * S / (1 + a * S) = h ↔ a = h / (1 - h) / S := by
  rw [div_eq_iff (by positivity : 1 + a * S ≠ 0), eq_div_iff hS.ne',
    eq_div_iff (sub_pos.mpr hh).ne']
  constructor <;> intro he <;> linear_combination he

/-- The independent Gaussian effect prior with effect-scale variance $\sigma_a^2$ has expected
relative genetic variance $\sigma_a^2 S$, where $S$ is the included variance
(`includedVariance X γ`). Calibrating its ratio to total expected variance by $h \in (0,1)$ gives
effect-scale variance $\frac{h}{1-h}\cdot\frac{1}{S}$.
An independent uniform prior on $h$ induces this conditional effect-scale prior,
with smaller per-effect variance when total included covariate variance increases.
The odds $h/(1-h)$ have density $z \mapsto (1+z)^{-2}$ on the positive half-line, survival
probability $(1+t)^{-1}$ for $t \ge 0$, and infinite first moment.

The sample size and residual precision are positive. The calibration and model
prior are restricted to positive total included variance; this excludes empty
models and models whose included covariates all have zero variance. Covariates
are centered but need not be orthogonal. The uniform parameter is the ratio of
expected variances, not the expectation of actual PVE. The source's description
of the induced PVE prior as roughly flat is qualitative, without a stated error
bound; the exact uniform-law conclusion below concerns the calibrated proxy.

Source: Y. Guan and M. Stephens, “Bayesian variable selection regression for
genome-wide association studies and other large-scale problems”, The Annals of
Applied Statistics 5 (2011), 1780–1815, https://doi.org/10.1214/11-AOAS455,
§2.1, equations (2.9)–(2.13), and §3.2. -/
public theorem pve_calibrated_effect_size_prior
    {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n)
    (hcentered : ∀ j, ∑ i, X i j = 0) (γ : Fin p → Bool)
    (τ : ℝ) (hτ : 0 < τ) (σa : ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → Fin p → ℝ)
    (hβindep : iIndepFun (fun j ω => β ω j) P)
    (hβlaw : ∀ j, HasLaw (fun ω => β ω j)
      (if γ j then gaussianReal 0 (Real.toNNReal ((σa : ℝ) ^ 2 / τ))
        else Measure.dirac 0) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (H : Ω' → ℝ) (G : Ω' → Fin p → Bool)
    (hH : MeasureTheory.pdf.IsUniform H (Set.Ioo 0 1) Q volume)
    (hG : Measurable G) (hHG : IndepFun H G Q)
    (hmodels : ∀ᵐ ω ∂Q, 0 < includedVariance X (G ω)) :
    Integrable (fun ω => relativeGeneticVariance X (β ω) τ) P ∧
    (∫ ω, relativeGeneticVariance X (β ω) τ ∂P) =
      (σa : ℝ) ^ 2 * includedVariance X γ ∧
    (∀ b : Fin p → ℝ,
      0 ≤ proportionVarianceExplained X b τ ∧ proportionVarianceExplained X b τ < 1) ∧
    (∀ h ∈ Set.Ioo (0 : ℝ) 1, 0 < includedVariance X γ →
      ((σa : ℝ) ^ 2 * includedVariance X γ /
          (1 + (σa : ℝ) ^ 2 * includedVariance X γ) = h ↔
        (σa : ℝ) ^ 2 = calibratedEffectVariance X γ h)) ∧
    (∀ (γ₁ γ₂ : Fin p → Bool) (h : ℝ), h ∈ Set.Ioo (0 : ℝ) 1 →
      0 < includedVariance X γ₁ → includedVariance X γ₁ < includedVariance X γ₂ →
      0 < calibratedEffectVariance X γ₂ h ∧
        calibratedEffectVariance X γ₂ h < calibratedEffectVariance X γ₁ h) ∧
    (∀ g : Fin p → Bool, 0 < includedVariance X g → 0 < Q {ω | G ω = g} →
      HasLaw (fun ω => calibratedEffectVariance X (G ω) (H ω))
        ((cond (volume : Measure ℝ) (Set.Ioo 0 1)).map
          (calibratedEffectVariance X g)) (cond Q {ω | G ω = g})) ∧
    MeasureTheory.pdf.IsUniform
      (fun ω => calibratedEffectVariance X (G ω) (H ω) * includedVariance X (G ω) /
        (1 + calibratedEffectVariance X (G ω) (H ω) * includedVariance X (G ω)))
      (Set.Ioo 0 1) Q volume ∧
    HasLaw (fun ω => H ω / (1 - H ω))
      (volume.withDensity uniformOddsDensity) Q ∧
    (∀ t : ℝ, 0 ≤ t → Q {ω | t < H ω / (1 - H ω)} =
      ENNReal.ofReal ((1 + t)⁻¹)) ∧
    (∫⁻ ω, ENNReal.ofReal (H ω / (1 - H ω)) ∂Q) = ∞ := by
  obtain ⟨hint, hmean⟩ := predictor_moment X γ hτ σa hβindep hβlaw
  have hmem : ∀ᵐ ω ∂Q, H ω ∈ Set.Ioo (0 : ℝ) 1 :=
    (HasLaw.ae_iff hH (measurable_mem.mpr measurableSet_Ioo)).2 (ae_cond_mem measurableSet_Ioo)
  have hlaw := uniform_odds_law hH
  have htail := odds_survival hH
  refine ⟨hint, hmean, ?_, ?_, ?_, ?_, ?_, hlaw, htail, ?_⟩
  · intro b
    have hv : 0 ≤ relativeGeneticVariance X b τ := by
      rw [relativeGeneticVariance_eq_centered X hcentered]
      exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by exact_mod_cast hn.le)) hτ.le
    exact ⟨div_nonneg hv (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
  · intro h hh hS
    exact calibration_iff (sq_nonneg _) hS hh.2
  · intro g₁ g₂ h hh h₁ h₂
    have hpos := div_pos hh.1 (sub_pos.mpr hh.2)
    exact ⟨div_pos hpos (h₁.trans h₂), div_lt_div_of_pos_left hpos h₁ h₂⟩
  · intro g _ hg
    have hf : Measurable (calibratedEffectVariance X g) := by
      unfold calibratedEffectVariance
      fun_prop
    have hfixed := (hasLaw_map hf.aemeasurable).comp (law_on_fiber hH hG hHG hg)
    apply hfixed.congr
    exact ae_cond_of_forall_mem (hG (measurableSet_singleton g))
      (fun ω (hω : G ω = g) => congrArg (fun g' => calibratedEffectVariance X g' (H ω)) hω)
  · apply HasLaw.congr hH
    filter_upwards [hmem, hmodels] with ω hh hS
    have ha : 0 ≤ calibratedEffectVariance X (G ω) (H ω) :=
      (div_pos (div_pos hh.1 (sub_pos.mpr hh.2)) hS).le
    exact (calibration_iff ha hS hh.2).2 rfl
  · apply odds_mean_infinite hlaw.aemeasurable _ htail
    filter_upwards [hmem] with ω hh
    exact (div_pos hh.1 (sub_pos.mpr hh.2)).le

end WantedExt.Biology.PVECalibratedEffectSizePriorWanted
