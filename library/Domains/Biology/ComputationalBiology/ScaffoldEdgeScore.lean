/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalCDFPointwise
public import MathlibExt.Probability.Causality.CausalIdentification
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scores for links spanning a gap

The continuous placement model and descriptive scores of K. Sahlin et al., *BESST — Efficient
scaffolding of large fragmented assemblies* (2014), doi:10.1186/1471-2105-15-281, Methods,
Theorem 1 and Additional file 1 §§2.1–2.2. Lengths use the same physical units throughout.
For a positive library variance `v = σ²`, use the physical `N(μ, v)` insert-size density `f`.
Additional file 1 §2.1 prints the boundary sum `q` with standard-normal densities evaluated at
standardized knots. Divide that sum by `σ` to obtain `boundaryDensity`, the physical second gap
derivative required by Theorem 1. The SD is computed from the normalized finite placement law.
Agreement in empirical shape alone does not guarantee acceptance: the spread ratio must also pass.
This is a descriptive edge score, not a calibrated test or an assembly guarantee. Both arrays are
centered in the gap-facing frame, correcting the raw-mean reading of the paper's first transform.
For at least two valid paired placements the measured spread uses the same pairs and divisor `n-1`;
this is an estimator convention, not a claim that the source proves unbiasedness.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace Domains.Biology.ComputationalBiology.ScaffoldEdgeScore

/-- Read length and shorter and longer contig lengths, in bases, with `0 < read ≤ short ≤ long`. -/
structure Lengths where
  read : ℕ
  short : ℕ
  long : ℕ
  read_pos : 0 < read
  fits : read ≤ short
  ordered : short ≤ long

/-- Continuous interpolation of the count of positions realizing the observation `x`. -/
def placement (L : Lengths) (x : ℝ) : ℝ :=
  min (max (x - 2 * L.read + 1) 0)
    (min ((L.short : ℝ) - L.read + 1) (max ((L.short : ℝ) + L.long - x + 1) 0))

private theorem placement_continuous (L : Lengths) : Continuous (placement L) := by
  unfold placement
  fun_prop

private theorem placement_nonneg (L : Lengths) (x : ℝ) : 0 ≤ placement L x := by
  have h : (L.read : ℝ) ≤ L.short := by exact_mod_cast L.fits
  exact le_min (le_max_right _ _) (le_min (by linarith) (le_max_right _ _))

/-- The four knots of the placement trapezoid: endpoints `a,e` and shoulders `b,c`. -/
def Lengths.a (L : Lengths) : ℝ := 2 * L.read - 1

/-- Start of the flat part of the placement weight. -/
def Lengths.b (L : Lengths) : ℝ := L.short + (L.read : ℝ)

/-- End of the flat part (equal to the first shoulder for equal lengths). -/
def Lengths.c (L : Lengths) : ℝ := L.long + (L.read : ℝ)

/-- Right-hand endpoint, one past the largest discrete observation. -/
def Lengths.e (L : Lengths) : ℝ := L.short + (L.long : ℝ) + 1

private theorem knots (L : Lengths) : L.a < L.b ∧ L.b ≤ L.c ∧ L.c < L.e ∧
    L.b - L.a = L.e - L.c := by
  have h : (L.read : ℝ) ≤ L.short := by exact_mod_cast L.fits
  have h' : (L.short : ℝ) ≤ L.long := by exact_mod_cast L.ordered
  dsimp [Lengths.a, Lengths.b, Lengths.c, Lengths.e]
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

private theorem placement_knots (L : Lengths) (x : ℝ) :
    placement L x = min (max (x - L.a) 0) (min (L.b - L.a) (max (L.e - x) 0)) := by
  simp only [placement, Lengths.a, Lengths.b, Lengths.e]
  ring_nf

private theorem placement_pos (L : Lengths) {x : ℝ} (hx : x ∈ Ioo L.a L.e) : 0 < placement L x := by
  rw [placement_knots]
  exact lt_min (lt_max_of_lt_left (sub_pos.mpr hx.1))
    (lt_min (sub_pos.mpr (knots L).1) (lt_max_of_lt_left (sub_pos.mpr hx.2)))

/-- The finite placement measure before conditioning on the library insert size. -/
def placementMeasure (L : Lengths) : Measure ℝ :=
  (volume.restrict (Ioc L.a L.e)).withDensity (fun x => ENNReal.ofReal (placement L x))

/-- Relative Gaussian mass at displacement `d` for a prior `P` on gap-excluded link lengths.
It is a positive normalizer for finite nonzero `P` and `v > 0`; the zero prior gives zero. -/
def shiftedGaussianMass (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : ℝ :=
  gaussianMixtureDensity P v (μ - d)

/-- At an observed length `x` and gap `d`, the reflected location likelihood is the physical
library density at insert length `x + d` (for a positive library variance). -/
theorem gaussianPDFReal_reflected_location (μ : ℝ) (v : ℝ≥0) (x d : ℝ) :
    gaussianPDFReal x v (μ - d) = gaussianPDFReal μ v (x + d) := by
  simp only [gaussianPDFReal_def]
  rw [show (μ - d - x) ^ 2 = (x + d - μ) ^ 2 by ring]

/-- Law of the gap-excluded observation under a positive-variance Gaussian library and a
finite nonzero placement measure `P`. For other inputs this is the totalized Gaussian tilt. -/
abbrev weightedGaussianObservation (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :=
  gaussianLocationPosterior P v (μ - d)

/-- For a finite nonzero placement measure and positive library variance the ratio gives
the expectation of any posterior-integrable observable. As a totalized identity it holds for
all `P` and `h`, without implying a probability interpretation at zero mass. -/
theorem integral_weightedGaussianObservation (P : Measure ℝ) (μ : ℝ) (v : ℝ≥0) [NeZero v]
    (d : ℝ) (h : ℝ → ℝ) : (∫ x, h x ∂weightedGaussianObservation P μ v d) =
      (∫ x, h x * gaussianPDFReal μ v (x + d) ∂P) / shiftedGaussianMass P μ v d := by
  rw [integral_gaussianLocationPosterior, shiftedGaussianMass]
  simp_rw [gaussianPDFReal_reflected_location]

/-- Mean gap-excluded observation under a finite nonzero placement measure and positive library
variance. Differentiation in the gap, rather than the Gaussian observation, reverses the sign. -/
theorem integral_weightedGaussianObservation_id (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (∫ x, x ∂weightedGaussianObservation P μ v d) = μ - d -
      v * deriv (shiftedGaussianMass P μ v) d / shiftedGaussianMass P μ v d := by
  rw [integral_gaussianLocationPosterior_id, gaussianPosteriorMean_eq_add_mul_deriv_log,
    ((hasDerivAt_gaussianMixtureDensity P (v := v) (μ - d)).log
      (gaussianMixtureDensity_pos P (v := v) (μ - d)).ne').deriv]
  have hd : deriv (shiftedGaussianMass P μ v) d = -deriv (gaussianMixtureDensity P v) (μ - d) :=
    deriv_comp_const_sub _ _ _
  rw [hd, (hasDerivAt_gaussianMixtureDensity P (v := v) _).deriv, shiftedGaussianMass]
  ring

/-- For finite nonzero placement mass and positive library variance, reflection of the Gaussian
observation coordinate preserves the second logarithmic derivative in the variance formula. -/
theorem variance_weightedGaussianObservation (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    Var[id; weightedGaussianObservation P μ v d] = v * (1 + v *
      deriv (deriv fun k => log (shiftedGaussianMass P μ v k)) d) := by
  rw [variance_gaussianLocationPosterior, gaussianPosteriorSecondMoment_sub_sq_eq]
  let f := fun y => log (gaussianMixtureDensity P v y)
  have h : deriv (fun k => log (shiftedGaussianMass P μ v k)) = fun k => -deriv f (μ - k) :=
    funext fun k => deriv_comp_const_sub f μ k
  rw [h, deriv.fun_neg, deriv_comp_const_sub, neg_neg]

/-- For finite placement mass and positive library variance, differentiate the normalizing
integral in the gap by integrating the physical PDF's first derivative. -/
theorem hasDerivAt_shiftedGaussianMass (P : Measure ℝ) [IsFiniteMeasure P]
    (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : HasDerivAt (shiftedGaussianMass P μ v)
      (∫ x, (μ - (x + d)) / v * gaussianPDFReal μ v (x + d) ∂P) d := by
  apply ((hasDerivAt_gaussianMixtureDensity P (v := v) (μ - d)).comp_const_sub μ d).congr_deriv
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussianPDFReal_reflected_location]
  ring

private theorem prior_mass (L : Lengths) : placementMeasure L univ =
    ENNReal.ofReal (∫ x in L.a..L.e, placement L x) := by
  have h := knots L
  have hae : L.a ≤ L.e := le_trans h.1.le (le_trans h.2.1 h.2.2.1.le)
  rw [placementMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    intervalIntegral.integral_of_le hae, ofReal_integral_eq_lintegral_ofReal]
  · exact ((placement_continuous L).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ (placement_nonneg L)

instance (L : Lengths) : IsFiniteMeasure (placementMeasure L) :=
  ⟨by rw [prior_mass]; exact ENNReal.ofReal_lt_top⟩

instance (L : Lengths) : NeZero (placementMeasure L) := by
  constructor
  intro h
  have hk := knots L
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((placement_continuous L).intervalIntegrable L.a L.e) (fun _ hx => placement_pos L hx)
    (hk.1.trans_le (hk.2.1.trans hk.2.2.1.le))
  have hmass := prior_mass L
  rw [h] at hmass
  exact (ENNReal.ofReal_pos.mpr hp).ne' hmass.symm

private theorem integral_placementMeasure (L : Lengths) (h : ℝ → ℝ) :
    (∫ x, h x ∂placementMeasure L) = ∫ x in L.a..L.e, placement L x * h x := by
  have hk := knots L
  rw [intervalIntegral.integral_of_le (hk.1.le.trans (hk.2.1.trans hk.2.2.1.le))]
  change (∫ x, h x ∂(volume.restrict _).withDensity
    (fun x => ((placement L x).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (placement_continuous L).measurable.real_toNNReal]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (placement_nonneg L _)]

/-- For feasible read/contig lengths and positive library variance `v`, the normalizer is the
integral of `placement L x * f (x + d)` from `L.a` to `L.e`, where `f` is the `N(μ,v)` density.
The placement count is not divided by its integral. -/
theorem mass_eq_interval (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    shiftedGaussianMass (placementMeasure L) μ v d =
      ∫ x in L.a..L.e, placement L x * gaussianPDFReal μ v (x + d) := by
  rw [shiftedGaussianMass, gaussianMixtureDensity, integral_placementMeasure]
  simp only [gaussianPDFReal_reflected_location]

/-- Every feasible pair of contigs has positive normalizing mass for every gap, for positive
library variance. This asserts positivity, not that every gap is well supported by data. -/
theorem mass_pos (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    0 < shiftedGaussianMass (placementMeasure L) μ v d :=
  gaussianMixtureDensity_pos _ _

private theorem rise (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.a L.b) : placement L x = x - L.a := by
  obtain ⟨_, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, max_eq_left (by linarith), min_eq_left]
  exact le_min (by linarith) ((by linarith : x - L.a ≤ L.e - x).trans (le_max_left _ _))

private theorem flat (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.b L.c) : placement L x = L.b - L.a := by
  obtain ⟨hab, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, min_eq_left ((by linarith : L.b - L.a ≤ L.e - x).trans (le_max_left _ _)),
    min_eq_right ((by linarith : L.b - L.a ≤ x - L.a).trans (le_max_left _ _))]

private theorem fall (L : Lengths) {x : ℝ} (hx : x ∈ Icc L.c L.e) : placement L x = L.e - x := by
  obtain ⟨_, hbc, _, he⟩ := knots L
  obtain ⟨h₁,h₂⟩ := hx
  rw [placement_knots, max_eq_left (by linarith : 0 ≤ L.e - x),
    min_eq_right (by linarith : L.e - x ≤ L.b - L.a),
    min_eq_right ((by linarith : L.e - x ≤ x - L.a).trans (le_max_left _ _))]

private theorem affine_ibp (a b slope t : ℝ) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : (∫ x in a..b, (slope * x + t) * f' x) =
      (slope * b + t) * f b - (slope * a + t) * f a - slope * ∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => slope)
  · intro x _
    simpa using ((hasDerivAt_id' x).const_mul slope).add_const t
  · exact fun x _ => hf x
  · exact continuous_const.intervalIntegrable _ _
  · exact hc.intervalIntegrable _ _

/-- For a feasible placement trapezoid with knots `a ≤ b ≤ c ≤ e`, let the real function `f`
have derivative `f'` everywhere, with `f'` continuous. Then the integral of `placement L * f'`
from `a` to `e` equals the integral of `f` from `c` to `e` minus its integral from `a` to `b`.
The internal boundary terms cancel even when the shoulders coincide. -/
theorem placement_integral_derivative (L : Lengths) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    (∫ x in L.a..L.e, placement L x * f' x) = (∫ x in L.c..L.e, f x) - ∫ x in L.a..L.b, f x := by
  obtain ⟨hab, hbc, hce, height⟩ := knots L
  have hi : Continuous (fun x => placement L x * f' x) := (placement_continuous L).mul hc
  have piece (a b s t : ℝ) (hab : a ≤ b) (hw : ∀ x ∈ Icc a b, placement L x = s * x + t) :
      (∫ x in a..b, placement L x * f' x) =
        (s * b + t) * f b - (s * a + t) * f a - s * ∫ x in a..b, f x := by
    refine (intervalIntegral.integral_congr ?_).trans (affine_ibp a b s t hf hc)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact congrArg (· * f' x) (hw x hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable L.a L.b)
    (hi.intervalIntegrable L.b L.e), ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable L.b L.c) (hi.intervalIntegrable L.c L.e),
    piece _ _ 1 (-L.a) hab.le (fun _ hx => by rw [rise L hx]; ring),
    piece _ _ 0 (L.b - L.a) hbc (fun _ hx => by rw [flat L hx]; ring),
    piece _ _ (-1) L.e hce.le (fun _ hx => by rw [fall L hx]; ring)]
  linear_combination (f L.c) * height

/-- The first gap derivative is the difference of Gaussian masses on the falling and rising
ramps of the placement trapezoid. -/
theorem hasDerivAt_mass (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    HasDerivAt (shiftedGaussianMass (placementMeasure L) μ v)
      ((∫ x in L.c..L.e, gaussianPDFReal μ v (x + d)) -
        ∫ x in L.a..L.b, gaussianPDFReal μ v (x + d)) d := by
  apply (hasDerivAt_shiftedGaussianMass (placementMeasure L) μ v d).congr_deriv
  rw [integral_placementMeasure]
  apply placement_integral_derivative
  · exact fun x => (hasDerivAt_gaussianPDFReal_argument μ v (x + d)).comp_add_const x d
  · have hc : Continuous (gaussianPDFReal μ v) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasDerivAt_gaussianPDFReal_argument μ v y).continuousAt
    fun_prop

private theorem shifted_interval_derivative {f : ℝ → ℝ} (hf : Continuous f) (a b d : ℝ) :
    HasDerivAt (fun k => ∫ x in a..b, f (x + k)) (f (b + d) - f (a + d)) d := by
  let F := fun t => ∫ x in (0 : ℝ)..t, f x
  have hF (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  convert ((hF (b + d)).comp_const_add b d).sub ((hF (a + d)).comp_const_add a d) using 1
  ext k
  rw [intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable 0 _) (hf.intervalIntegrable 0 _)]
  rfl

/-- The signed sum of the four **physical** Gaussian densities. Using standard normal densities
at standardized endpoints without dividing by the standard deviation would scale this by `σ`. -/
def boundaryDensity (L : Lengths) (μ : ℝ) (v : ℝ≥0) (d : ℝ) : ℝ :=
  gaussianPDFReal μ v (L.a + d) + gaussianPDFReal μ v (L.e + d) -
    gaussianPDFReal μ v (L.b + d) - gaussianPDFReal μ v (L.c + d)

/-- The second gap derivative of the normalizing integral equals the four boundary densities. -/
theorem hasDerivAt_deriv_mass (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    HasDerivAt (deriv (shiftedGaussianMass (placementMeasure L) μ v))
      (boundaryDensity L μ v d) d := by
  have hc : Continuous (gaussianPDFReal μ v) := continuous_iff_continuousAt.mpr
    fun y => (hasDerivAt_gaussianPDFReal_argument μ v y).continuousAt
  rw [show deriv (shiftedGaussianMass (placementMeasure L) μ v) = _ from
    funext fun k => (hasDerivAt_mass L μ v k).deriv]
  exact ((shifted_interval_derivative hc L.c L.e d).sub
    (shifted_interval_derivative hc L.a L.b d)).congr_deriv (by unfold boundaryDensity; ring)

/-- Integrating the second spatial derivative of the physical Gaussian gives precisely the
four boundary terms, not the sum of four unscaled standard-normal ordinates. -/
theorem integral_pdf_second_eq_boundary (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    (∫ x in L.a..L.e, placement L x * deriv (deriv (gaussianPDFReal μ v)) (x + d)) =
      boundaryDensity L μ v d := by
  let f := gaussianPDFReal μ v
  have hf (y : ℝ) : HasDerivAt f (deriv f y) y :=
    (hasDerivAt_gaussianPDFReal_argument μ v y).differentiableAt.hasDerivAt
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have h₁ : deriv f = fun y => (μ - y) / v * f y :=
    funext fun y => (hasDerivAt_gaussianPDFReal_argument μ v y).deriv
  have h₂ (y : ℝ) : HasDerivAt (deriv f)
      ((-1 / v) * f y + (μ - y) / v * deriv f y) y := by
    have hm : HasDerivAt (fun z : ℝ => (μ - z) / v * f z)
        ((-1 / v) * f y + (μ - y) / v * deriv f y) y := by
      convert ((((hasDerivAt_id' y).const_sub μ).div_const (v : ℝ)).mul (hf y)) using 1
    exact h₁.symm ▸ hm
  have hc₁ : Continuous (deriv f) := by rw [h₁]; fun_prop
  have hc₂ : Continuous (deriv (deriv f)) := by
    rw [show deriv (deriv f) = _ from funext fun y => (h₂ y).deriv]
    fun_prop
  have ft (a b : ℝ) : (∫ x in a..b, deriv f (x + d)) = f (b + d) - f (a + d) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hf (x + d)).comp_add_const x d)
      ((hc₁.comp (continuous_id.add_const d)).intervalIntegrable _ _)
  rw [placement_integral_derivative L (f := fun x => deriv f (x + d))
    (fun x => (h₂ (x + d)).differentiableAt.hasDerivAt.comp_add_const x d)
    (hc₂.comp (continuous_id.add_const d)), ft, ft]
  unfold boundaryDensity
  dsimp [f]
  ring

/-- For feasible lengths and library variance `v = σ² > 0`, the variance under the normalized
placement-weighted law is `v + v²(q/g − (g'/g)²)`. Here `f` is the physical `N(μ,v)` PDF,
`g(d)` integrates the placement count against `f(x+d)` over the feasible interval, and
`q(d) = boundaryDensity L μ v d` is the signed sum of `f` at the four displaced knots. -/
theorem observation_variance (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    let g := shiftedGaussianMass (placementMeasure L) μ v
    Var[id; weightedGaussianObservation (placementMeasure L) μ v d] =
      v + (v : ℝ) ^ 2 * (boundaryDensity L μ v d / g d - (deriv g d / g d) ^ 2) := by
  intro g
  have h₁ (k : ℝ) : HasDerivAt g (deriv g k) k :=
    (hasDerivAt_mass L μ v k).differentiableAt.hasDerivAt
  have hpos (k : ℝ) : 0 < g k := mass_pos L μ v k
  have hlog : deriv (fun k => log (g k)) = fun k => deriv g k / g k :=
    funext fun k => ((h₁ k).log (hpos k).ne').deriv
  have h₂ : HasDerivAt (fun k => deriv g k / g k)
      ((boundaryDensity L μ v d * g d - deriv g d * deriv g d) / g d ^ 2) d :=
    (hasDerivAt_deriv_mass L μ v d).div (h₁ d) (hpos d).ne'
  rw [variance_weightedGaussianObservation]
  change ↑v * (1 + ↑v * deriv (deriv fun k => log (g k)) d) = _
  rw [hlog, h₂.deriv]
  field_simp [(hpos d).ne']

/-- Conditional observation spread (not the spread of an unweighted library). -/
def observationSpread (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) : ℝ :=
  √(Var[id; weightedGaussianObservation (placementMeasure L) μ v d])

/-- BESST Theorem 1 in physical units. For feasible lengths and `v = σ² > 0`, the conditional
standard deviation is the square root of the displayed nonnegative variance. Its boundary sum
uses the physical `N(μ,v)` density; divide the standardized sum printed in Additional file 1
§2.1 by `σ` before using it in this formula. -/
theorem observationSpread_formula (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    let g := shiftedGaussianMass (placementMeasure L) μ v
    let V := v + (v : ℝ) ^ 2 * (boundaryDensity L μ v d / g d - (deriv g d / g d) ^ 2)
    0 ≤ V ∧ observationSpread L μ v d = √V := by
  dsimp only
  rw [← observation_variance]
  exact ⟨variance_nonneg _ _, rfl⟩

/-- Ratio similarity of two positive spreads; if either spread is zero or invalid, explicitly
reject the comparison with score zero. -/
def variation (model observed : ℝ) : ℝ :=
  if 0 < model ∧ 0 < observed then min (model / observed) (observed / model) else 0

/-- The ratio score lies in the unit interval, including its explicit degenerate convention. -/
theorem variation_mem (model observed : ℝ) : variation model observed ∈ Icc (0 : ℝ) 1 := by
  unfold variation
  split_ifs with h
  · refine ⟨le_min (div_nonneg h.1.le h.2.le) (div_nonneg h.2.le h.1.le), ?_⟩
    rcases le_total model observed with hl | hr
    · exact (min_le_left _ _).trans ((div_le_one h.2).mpr hl)
    · exact (min_le_right _ _).trans ((div_le_one h.1).mpr hr)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Descriptive dispersity of two already transformed nonempty paired samples: one minus the
supremum distance between their empirical CDFs. No independence assumption is involved. -/
def dispersity {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  1 - ⨆ t : ℝ, |empCDF x t - empCDF y t|

private theorem cdf_bounds {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    empCDF x t ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold empCDF
  refine ⟨by positivity, (div_le_one hn).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => x i ≤ t)).trans_eq (by simp)

private theorem cdf_gap_bound {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (t : ℝ) :
    |empCDF x t - empCDF y t| ≤ 1 := by
  obtain ⟨hx, hx'⟩ := cdf_bounds x t
  obtain ⟨hy, hy'⟩ := cdf_bounds y t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every nonempty pair of samples has dispersity in `[0,1]`, whether or not the samples
are independent. The supremum is bounded by one and dominates each observed CDF gap. -/
theorem dispersity_mem {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : dispersity x y ∈ Icc (0 : ℝ) 1 := by
  have hu := ciSup_le (cdf_gap_bound x y)
  have hl := le_ciSup (f := fun t : ℝ => |empCDF x t - empCDF y t|)
    (show BddAbove _ from ⟨1, by rintro _ ⟨t, rfl⟩; exact cdf_gap_bound x y t⟩) 0
  exact ⟨sub_nonneg.mpr hu, sub_le_self _ ((abs_nonneg _).trans hl)⟩

/-- Total edge score: both components must strictly exceed one half. -/
def edgeScore (s t : ℝ) : ℝ := if 1 / 2 < s ∧ 1 / 2 < t then s + t else 0

/-- For components in the unit interval, acceptance (a nonzero score) is equivalent to both
strict tests. An accepted sum lies in `(1,2]`, and a rejected edge scores zero. -/
theorem edgeScore_spec {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (edgeScore s t ≠ 0 ↔ 1 / 2 < s ∧ 1 / 2 < t) ∧
      (edgeScore s t = 0 ∨ edgeScore s t ∈ Ioc (1 : ℝ) 2) := by
  unfold edgeScore
  split_ifs with h
  · have hsum : 1 < s + t := by linarith [h.1, h.2]
    exact ⟨iff_of_true (by linarith) h, Or.inr ⟨hsum, by linarith [hs.2, ht.2]⟩⟩
  · exact ⟨iff_of_false (fun hn => hn rfl) h, Or.inl rfl⟩

open MathlibExt.Probability.Causality (popMean popVar)

private theorem mean_add {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c : ℝ) :
    popMean (fun i => x i + c) = popMean x + c := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [popMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Reflecting a nonempty sample about any origin `m` and then subtracting the mean of the
*reflected* sample gives `mean(x) - xᵢ`, independently of `m`. Subtracting the raw mean after
reflection instead would leave a residual offset `m - 2 mean(x)`. -/
theorem center_reflection {n : ℕ} [NeZero n] (x : Fin n → ℝ) (m : ℝ) (i : Fin n) :
    (m - x i) - popMean (fun j => m - x j) = popMean x - x i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [popMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Descriptive shape similarity of nonempty paired coordinates: center the first sample after
reflection and center the second without reflection, then compare their empirical CDFs. -/
def pairedDispersity {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  dispersity (fun i => popMean x - x i) (fun i => y i - popMean y)

/-- Independently translating either nonempty coordinate sample leaves its centered shape
and hence the descriptive dispersity unchanged. -/
theorem pairedDispersity_translate {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (a b : ℝ) :
    pairedDispersity (fun i => x i + a) (fun i => y i + b) = pairedDispersity x y := by
  unfold pairedDispersity
  rw [mean_add, mean_add]
  simp

private theorem var_translate {n : ℕ} [NeZero n] (z : Fin n → ℝ) (a : ℝ) :
    popVar (fun i => z i + a) = popVar z := by simp [popVar, mean_add]

/-- Sample standard deviation of paired gap-excluded observations, using divisor `n-1` for
`n ≥ 2` and explicitly returning zero otherwise. Measure `x` from the first contig's outer end
and `y` from the second contig's gap-facing end, in the same length units and using consistent
fragment endpoints. On a first contig of length `m` the observed length is `(m-xᵢ)+yᵢ`;
its sample SD is that of `yᵢ-xᵢ`, since `m` is constant. -/
def pairedSpread {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if 2 ≤ n then √(popVar fun i => y i - x i) else 0

/-- For at least two pairs, the observed SD equals the square root of the `n-1` variance of
the *actual sums* of the two gap-facing distances; the first-contig length `m` cancels. -/
theorem pairedSpread_eq_distances {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) (m : ℝ) :
    pairedSpread x y = √(popVar fun i => (m - x i) + y i) := by
  have : NeZero n := ⟨by omega⟩
  rw [pairedSpread, ite_eq_left hn, show (fun i => (m - x i) + y i) =
    (fun i => (y i - x i) + m) from funext fun i => by ring, var_translate]

/-- Changing the two coordinate origins changes every observed link length by the same
constant. It cannot change the sample SD; this also holds under the small-sample convention. -/
theorem pairedSpread_translate {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) :
    pairedSpread (fun i => x i + a) (fun i => y i + b) = pairedSpread x y := by
  by_cases hn : 2 ≤ n
  · have : NeZero n := ⟨by omega⟩
    rw [pairedSpread, pairedSpread, ite_eq_left hn, ite_eq_left hn,
      show (fun i => y i + b - (x i + a)) = (fun i => (y i - x i) + (b - a)) from
        funext fun i => by ring, var_translate]
  · simp [pairedSpread, hn]

/-- Score a paired array for feasible contig/read lengths, library mean `μ`, positive library
variance `v` and a supplied gap estimate `d` (not fitted here). Coordinates `x` increase from
the first contig's outer end toward the gap, `y` from the second contig's gap-facing end away
from it. The same pairs give the `n-1` sample SD of gap-excluded lengths and the centered CDFs.
Compare that SD with the modeled conditional observation spread. Fewer than two pairs or zero
spread score zero. The numerical function does not validate read alignments or coordinates. -/
def linkScore (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ)
    {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    haveI : NeZero n := ⟨by omega⟩
    edgeScore (variation (observationSpread L μ v d) (pairedSpread x y)) (pairedDispersity x y)
  else 0

/-- Independently translating the positions on either contig leaves the complete raw-pair
score unchanged for fixed feasible lengths, positive library variance and supplied gap. -/
theorem linkScore_translate (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ)
    {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) :
    linkScore L μ v d (fun i => x i + a) (fun i => y i + b) = linkScore L μ v d x y := by
  by_cases hn : 2 ≤ n
  · simp [linkScore, hn, pairedSpread_translate, pairedDispersity_translate]
  · simp [linkScore, hn]

/-- For feasible contig/read lengths and positive library variance the raw-pair edge score is
zero or in `(1,2]`, without any independence or accuracy assumption. -/
theorem linkScore_range (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ)
    {n : ℕ} (x y : Fin n → ℝ) : linkScore L μ v d x y ∈ ({0} : Set ℝ) ∪ Ioc 1 2 := by
  by_cases hn : 2 ≤ n
  · rw [linkScore, dite_eq_left hn]
    have : NeZero n := ⟨by omega⟩
    exact (edgeScore_spec (variation_mem _ _) (dispersity_mem _ _)).2
  · simp [linkScore, hn]

end Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
