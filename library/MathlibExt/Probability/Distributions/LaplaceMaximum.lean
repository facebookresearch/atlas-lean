/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ExponentialMaximum
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.Distributions.Laplace
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# The maximum of the absolute values of independent Laplace variables

Two independent variables uniform on `[0, 1]` have a ratio whose logarithm is Laplace with
location `0` and scale `1`. The absolute value of a Laplace variable of location `0` and scale
`b > 0` is exponential with mean `b`, so the largest of `n` independent such absolute values has
distribution function `(1 - e^{-x/b}) ^ n` on `x ≥ 0` and the density `(n / b) e^{-x/b}
(1 - e^{-x/b}) ^ (n-1)` there; the probability of exceeding `x` is `1 - (1 - e^{-x/b}) ^ n`.
This is the null model of Baumgarten, Rumpf, Kessler and Schulz (2024) for the differential
binding score of a sequence variant and for the largest such score over the subsequences that
overlap the variant.

The Laplace law is `ProbabilityTheory.laplaceMeasure` of
`MathlibExt.Probability.Distributions.Laplace`, the exponential law is Mathlib's
`ProbabilityTheory.expMeasure`, and the uniform law on `[0, 1]` is Lebesgue measure restricted
to `[0, 1]`.

## Main results

* `ProbabilityTheory.map_log_div_uniformIcc`, `ProbabilityTheory.hasLaw_log_div_of_uniform`: the
  logarithm of a ratio of independent uniform variables is Laplace of location `0`, scale `1`;
* `ProbabilityTheory.map_abs_laplaceMeasure`,
  `ProbabilityTheory.hasLaw_abs_of_hasLaw_laplaceMeasure`: the absolute value of a Laplace
  variable of scale `b > 0` is exponential of rate `1 / b`;
* `ProbabilityTheory.measureReal_iSup_abs_le`: the distribution function of the largest absolute
  value of `n ≥ 1` independent Laplace variables;
* `ProbabilityTheory.laplace_null_of_max_abs`: all of these together, with the density of the
  largest absolute value and the upper tail used as a `p`-value.

## Implementation notes

The distribution function of the largest absolute value comes from
`ProbabilityTheory.iIndepFun.measureReal_iSup_le`
(`MathlibExt.Probability.Distributions.ExponentialMaximum`). Laws are compared through their
values on the intervals `(-∞, t]` (`MeasureTheory.Measure.ext_of_Iic`), which for the Laplace
law are computed from the density by the fundamental theorem of calculus. The ratio `W / Z` is
read with `w / 0` and `log 0` taken as `0`; those values occur only on a null set of the unit
square. In the law of the largest absolute value, the variables need only be almost everywhere
measurable, as `HasLaw` gives.

## References

* N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for identifying
  single nucleotide variants that affect transcription factor binding*, iScience 27 (2024)
  109765, STAR Methods.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {b : ℝ}

-- The Laplace density is continuous, hence integrable on every compact interval.
private theorem continuous_laplacePDFReal (m b : ℝ) : Continuous (laplacePDFReal m b) := by
  unfold laplacePDFReal
  fun_prop

-- The Laplace law of a symmetric interval `[-t, t]`, `t ≥ 0`.
private theorem laplaceMeasure_Icc (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    laplaceMeasure 0 b (Icc (-t) t) = ENNReal.ofReal (1 - Real.exp (-t / b)) := by
  have hint : IntegrableOn (laplacePDFReal 0 b) (Icc (-t) t) :=
    (continuous_laplacePDFReal 0 b).integrableOn_Icc
  rw [laplaceMeasure, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (laplacePDFReal_nonneg hb 0)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  have hsplit : ∫ z in (-t)..t, laplacePDFReal 0 b z =
      (∫ z in (-t)..(0 : ℝ), laplacePDFReal 0 b z) + ∫ z in (0 : ℝ)..t, laplacePDFReal 0 b z :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_laplacePDFReal 0 b).intervalIntegrable _ _)
      ((continuous_laplacePDFReal 0 b).intervalIntegrable _ _)).symm
  have hneg : ∫ z in (-t)..(0 : ℝ), laplacePDFReal 0 b z =
      Real.exp 0 / 2 - Real.exp (-t / b) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun z => Real.exp (z / b) / (2 * b)) fun z hz => ?_]
    · have hderiv : ∀ z ∈ uIcc (-t) (0 : ℝ),
          HasDerivAt (fun z => Real.exp (z / b) / 2) (Real.exp (z / b) / (2 * b)) z := by
        intro z _
        have h := ((hasDerivAt_id z).div_const b).exp.div_const 2
        simp only [id_eq] at h
        convert h using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_exp.comp (continuous_id.div_const b)).div_const (2 * b)).intervalIntegrable
          _ _)]
      simp
    · rw [Set.uIcc_of_le (by linarith)] at hz
      rw [laplacePDFReal, sub_zero, abs_of_nonpos hz.2]
      ring_nf
  have hpos : ∫ z in (0 : ℝ)..t, laplacePDFReal 0 b z =
      -(Real.exp (-t / b) / 2) - -(Real.exp 0 / 2) := by
    rw [intervalIntegral.integral_congr (g := fun z => Real.exp (-z / b) / (2 * b)) fun z hz => ?_]
    · have hderiv : ∀ z ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun z => -(Real.exp (-z / b) / 2)) (Real.exp (-z / b) / (2 * b)) z := by
        intro z _
        have h : HasDerivAt (fun z : ℝ => -(Real.exp (-z / b) / 2))
            (-(Real.exp (-z / b) * (-1 / b) / 2)) z :=
          ((((hasDerivAt_id z).neg.div_const b).exp.div_const 2).neg).congr_deriv (by
            simp [id_eq])
        convert h using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_exp.comp (continuous_neg.div_const b)).div_const
          (2 * b)).intervalIntegrable _ _)]
      norm_num
    · rw [Set.uIcc_of_le ht] at hz
      rw [laplacePDFReal, sub_zero, abs_of_nonneg hz.1]
  rw [hsplit, hneg, hpos, Real.exp_zero]
  ring

-- The exponential law of an interval `(-∞, t]`.
private theorem expMeasure_Iic {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(r * t)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_measureReal (measure_ne_top _ _), ← cdf_eq_real, cdf_expMeasure_eq hr]

/-- **Absolute value of the Laplace law.** For a scale `b > 0`, the image
of the Laplace law of location `0` and scale `b` under `x ↦ |x|` is the exponential law of rate
`1 / b`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 3 to 5.
The distribution function of the absolute value is $0$ for $x<0$ and $1-e^{-x/b}$ for $x\ge 0$.
The proof is derived here: for `t ≥ 0` the Laplace law gives `[-t, t]` the mass `1 - e^{-t/b}`,
which is the exponential distribution function of rate `1 / b`. -/
theorem map_abs_laplaceMeasure (hb : 0 < b) :
    (laplaceMeasure 0 b).map (fun x => |x|) = expMeasure b⁻¹ := by
  have hp := isProbabilityMeasure_laplaceMeasure hb 0
  have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
  have : IsProbabilityMeasure ((laplaceMeasure 0 b).map fun x => |x|) := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply habs measurableSet_Iic, expMeasure_Iic (inv_pos.2 hb),
    show (fun x : ℝ => |x|) ⁻¹' Iic t = Icc (-t) t from by ext x; simp [abs_le]]
  rcases le_or_gt 0 t with ht | ht
  · rw [laplaceMeasure_Icc hb ht, ite_eq_left ht]
    congr 1
    rw [inv_mul_eq_div, neg_div]
  · rw [Set.Icc_eq_empty (by linarith), measure_empty, ite_eq_right (not_le.2 ht),
      ENNReal.ofReal_zero]

/-- **Absolute value of a Laplace random variable.** If `X` has
the Laplace law of location `0` and scale `b > 0`, then `|X|` has the exponential law of rate
`1 / b`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 3
to 5. The proof is derived here, from `map_abs_laplaceMeasure`. -/
theorem hasLaw_abs_of_hasLaw_laplaceMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hb : 0 < b) (hX : HasLaw X (laplaceMeasure 0 b) P) :
    HasLaw (fun ω => |X ω|) (expMeasure b⁻¹) P :=
  HasLaw.fun_comp ⟨(by fun_prop : Measurable (fun x : ℝ => |x|)).aemeasurable,
    map_abs_laplaceMeasure hb⟩ hX

/-- **Distribution function of the largest absolute value.** For `n ≥ 1` independent random
variables with the Laplace law of location `0` and scale `b > 0`, and every `x ≥ 0`,

`P(max_i |X i| ≤ x) = (1 - e^{-x/b}) ^ n`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 6
and 7, which give the distribution function of a maximum of independent variables and its value
`(1 - e^{-|x|/b})^n` for absolute Laplace variables. The proof is derived here, from
`map_abs_laplaceMeasure` and the distribution function of a maximum of independent random
variables. -/
theorem measureReal_iSup_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hb : 0 < b) (hn : 0 < n)
    (hX : ∀ i, HasLaw (X i) (laplaceMeasure 0 b) P) (hind : iIndepFun X P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ⨆ i, |X i ω| ≤ x} = (1 - Real.exp (-x / b)) ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have habs : iIndepFun (fun i ω => |X i ω|) P :=
    hind.comp (fun _ y => |y|) fun _ => by fun_prop
  rw [habs.measureReal_iSup_le x,
    Finset.prod_congr rfl fun i _ => by
      rw [measureReal_le_of_hasLaw_expMeasure (inv_pos.2 hb)
        (hasLaw_abs_of_hasLaw_laplaceMeasure hb (hX i)) hx, inv_mul_eq_div],
    Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, neg_div]

-- The derivative of `x ↦ (1 - e^{-x/b})^n`, the distribution function of the largest absolute
-- value, is the density below.
private theorem hasDerivAt_one_sub_exp_pow (hb : 0 < b) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => (1 - Real.exp (-x / b)) ^ n)
      ((n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1)) x := by
  have hinner : HasDerivAt (fun x : ℝ => -x / b) (-1 / b) x := by
    simpa using ((hasDerivAt_id x).neg.div_const b)
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x / b)) (Real.exp (-x / b) / b) x := by
    have h := hinner.exp.const_sub 1
    convert h using 1
    field_simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasDerivAt_const x (1 : ℝ)
  · have h2 := h1.pow n
    convert h2 using 1
    rw [Nat.sub_one]
    field_simp

-- The candidate density of the largest absolute value, zero on the negative half-line.
private noncomputable def maxAbsDensity (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) else 0

private theorem maxAbsDensity_nonneg (hb : 0 < b) (n : ℕ) (x : ℝ) : 0 ≤ maxAbsDensity b n x := by
  rw [maxAbsDensity]
  split_ifs with hx
  · have h1 : Real.exp (-x / b) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
    have : (0 : ℝ) ≤ 1 - Real.exp (-x / b) := by linarith
    positivity
  · exact le_rfl

private theorem measurable_maxAbsDensity (b : ℝ) (n : ℕ) : Measurable (maxAbsDensity b n) := by
  unfold maxAbsDensity
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  fun_prop

-- The mass the candidate density gives to `(-∞, t]`.
private theorem withDensity_maxAbsDensity_Iic (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (maxAbsDensity b n x)) (Iic t) =
      ENNReal.ofReal (if 0 ≤ t then (1 - Real.exp (-t / b)) ^ n else 0) := by
  rw [withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt 0 t with ht | ht
  · rw [← Set.Iic_union_Ioc_eq_Iic ht, lintegral_union measurableSet_Ioc
      (Set.Iic_disjoint_Ioc le_rfl), ite_eq_left ht]
    have hzero : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (maxAbsDensity b n x) = 0 := by
      rw [setLIntegral_congr (μ := volume) (s := Iic (0 : ℝ)) (t := Iio (0 : ℝ))
        Iio_ae_eq_Iic.symm]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
      change ENNReal.ofReal (maxAbsDensity b n x) = 0
      rw [maxAbsDensity, ite_eq_right (not_le.2 hx), ENNReal.ofReal_zero]
    rw [hzero, zero_add]
    have hg : ∀ x ∈ Ioc (0 : ℝ) t, maxAbsDensity b n x =
        (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) :=
      fun x hx => ite_eq_left hx.1.le
    have hcont : Continuous fun x : ℝ =>
        (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) := by fun_prop
    have hint : IntegrableOn (maxAbsDensity b n) (Ioc 0 t) :=
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun x hx => (hg x hx).symm) measurableSet_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (maxAbsDensity_nonneg hb n))]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioc hg,
      ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_one_sub_exp_pow hb n x) (hcont.intervalIntegrable _ _)]
    simp [hn]
  · have : ∀ x ∈ Iic t, ENNReal.ofReal (maxAbsDensity b n x) = 0 := fun x hx => by
      rw [maxAbsDensity, ite_eq_right (not_le.2 (lt_of_le_of_lt hx ht)), ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Iic this, lintegral_zero,
      ite_eq_right (not_le.2 ht), ENNReal.ofReal_zero]

/-! ### The logarithm of a ratio of uniform variables -/

-- The standard Laplace law of `(-∞, t]`.
private theorem laplaceMeasure_one_Iic (t : ℝ) :
    laplaceMeasure 0 1 (Iic t) =
      ENNReal.ofReal (if t ≤ 0 then Real.exp t / 2 else 1 - Real.exp (-t) / 2) := by
  have hdens : ∀ x ≤ (0 : ℝ), laplacePDFReal 0 1 x = Real.exp x / 2 := fun x hx => by
    rw [laplacePDFReal, sub_zero, abs_of_nonpos hx]
    norm_num
  have hnonpos : ∀ u ≤ (0 : ℝ), laplaceMeasure 0 1 (Iic u) = ENNReal.ofReal (Real.exp u / 2) := by
    intro u hu
    rw [laplaceMeasure, withDensity_apply _ measurableSet_Iic]
    have hcongr : ∀ x ∈ Iic u, ENNReal.ofReal (laplacePDFReal 0 1 x) =
        ENNReal.ofReal (Real.exp x / 2) := fun x hx => by
      rw [hdens x (le_trans hx hu)]
    rw [setLIntegral_congr_fun measurableSet_Iic hcongr,
      ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_Iic u).div_const 2)
        (Filter.Eventually.of_forall fun x => by positivity),
      integral_div, integral_exp_Iic]
  rcases le_or_gt t 0 with ht | ht
  · rw [hnonpos t ht, ite_eq_left ht]
  · rw [ite_eq_right (not_le.2 ht), ← Set.Iic_union_Ioc_eq_Iic ht.le,
      measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hnonpos 0 le_rfl]
    have hcongr : ∀ x ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (laplacePDFReal 0 1 x) =
        ENNReal.ofReal (Real.exp (-x) / 2) := fun x hx => by
      rw [laplacePDFReal, sub_zero, abs_of_nonneg hx.1.le]
      norm_num
    have hcont : Continuous fun x : ℝ => Real.exp (-x) / 2 := by fun_prop
    rw [laplaceMeasure, withDensity_apply _ measurableSet_Ioc,
      setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => by positivity),
      ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(Real.exp (-x) / 2))
        (fun x _ => by
          have h : HasDerivAt (fun x : ℝ => -(Real.exp (-x) / 2))
              (-(Real.exp (-x) * -1 / 2)) x :=
            (((hasDerivAt_neg x).exp).div_const 2).neg
          convert h using 1
          ring)
        (hcont.intervalIntegrable _ _),
      ← ENNReal.ofReal_add (by positivity) (by
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have h2 : Real.exp (-0 : ℝ) = 1 := by norm_num
        rw [h2]
        linarith)]
    congr 1
    rw [neg_zero, Real.exp_zero]
    ring

-- The uniform law on `[0, 1]` is a probability measure.
private theorem isProbabilityMeasure_uniformIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

-- For `w > 0`, the uniform mass of the section `{z | log (w / z) ≤ t}`.
private theorem uniform_section (t : ℝ) {w : ℝ} (hw : 0 < w) :
    (volume.restrict (Icc (0 : ℝ) 1)) {z | Real.log (w / z) ≤ t} =
      ENNReal.ofReal (1 - min 1 (w * Real.exp (-t))) := by
  have hmeas : MeasurableSet {z : ℝ | Real.log (w / z) ≤ t} :=
    measurableSet_le (Real.measurable_log.comp (measurable_const.div measurable_id))
      measurable_const
  set a : ℝ := w * Real.exp (-t) with ha
  have ha0 : 0 < a := by positivity
  have hmem : ∀ z : ℝ, 0 < z → (Real.log (w / z) ≤ t ↔ a ≤ z) := by
    intro z hz
    have hlog : Real.log (w / z) ≤ t ↔ w / z ≤ Real.exp t := by
      rw [← Real.log_exp t, Real.log_le_log_iff (by positivity) (Real.exp_pos t), Real.log_exp]
    rw [hlog, div_le_iff₀ hz, ha]
    constructor
    · intro h
      calc w * Real.exp (-t) ≤ (Real.exp t * z) * Real.exp (-t) := by gcongr
        _ = z := by rw [mul_comm (Real.exp t) z, mul_assoc, ← Real.exp_add]; simp
    · intro h
      calc w = (w * Real.exp (-t)) * Real.exp t := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ z * Real.exp t := by gcongr
        _ = Real.exp t * z := mul_comm _ _
  rw [Measure.restrict_apply hmeas]
  rcases le_or_gt a 1 with hle | hgt
  · have h1 : Icc a 1 ⊆ {z : ℝ | Real.log (w / z) ≤ t} ∩ Icc 0 1 := by
      rintro z ⟨hz1, hz2⟩
      exact ⟨(hmem z (lt_of_lt_of_le ha0 hz1)).2 hz1, ⟨le_trans ha0.le hz1, hz2⟩⟩
    have h2 : {z : ℝ | Real.log (w / z) ≤ t} ∩ Icc 0 1 ⊆ Icc a 1 ∪ {(0 : ℝ)} := by
      rintro z ⟨hz1, hz2⟩
      rcases lt_or_eq_of_le hz2.1 with hz0 | hz0
      · exact Or.inl ⟨(hmem z hz0).1 hz1, hz2.2⟩
      · exact Or.inr (by simp [hz0.symm])
    have hunion : volume (Icc a 1 ∪ {(0 : ℝ)}) = volume (Icc a 1) := by
      refine le_antisymm ?_ (measure_mono Set.subset_union_left)
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_singleton, add_zero]
    have : volume ({z : ℝ | Real.log (w / z) ≤ t} ∩ Icc 0 1) = volume (Icc a 1) :=
      le_antisymm ((measure_mono h2).trans hunion.le) (measure_mono h1)
    rw [this, Real.volume_Icc, min_eq_right hle]
  · have hnull : {z : ℝ | Real.log (w / z) ≤ t} ∩ Icc 0 1 ⊆ {(0 : ℝ)} := by
      rintro z ⟨hz1, hz2⟩
      by_contra hz0
      have hzpos : 0 < z := lt_of_le_of_ne hz2.1 (Ne.symm (by simpa using hz0))
      have := (hmem z hzpos).1 hz1
      linarith [hz2.2]
    rw [measure_mono_null hnull Real.volume_singleton, min_eq_left hgt.le, sub_self,
      ENNReal.ofReal_zero]

-- `∫_0^u (1 - c w) dw`.
private theorem integral_one_sub_mul (c u : ℝ) :
    ∫ w in (0 : ℝ)..u, (1 - c * w) = u - c * u ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ => w - c * w ^ 2 / 2) (f' := fun w : ℝ => 1 - c * w) (a := 0) (b := u)
    (fun w _ => by
      have h : HasDerivAt (fun w : ℝ => w - c * w ^ 2 / 2) (1 - c * (2 * w ^ 1) / 2) w :=
        (hasDerivAt_id w).sub (((hasDerivAt_pow 2 w).const_mul c).div_const 2)
      convert h using 1
      ring)
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [h]
  ring

-- The average over the first coordinate of the section mass.
private theorem integral_uniform_section (t : ℝ) :
    ∫ w in Icc (0 : ℝ) 1, (1 - min 1 (w * Real.exp (-t))) =
      (if t ≤ 0 then Real.exp t / 2 else 1 - Real.exp (-t) / 2) := by
  set c : ℝ := Real.exp (-t) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hcont : Continuous fun w : ℝ => 1 - min 1 (w * c) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rcases le_or_gt t 0 with ht | ht
  · have hc1 : 1 ≤ c := Real.one_le_exp (by linarith)
    have hinv : (0 : ℝ) < c⁻¹ := inv_pos.2 hc0
    have hinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c⁻¹)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hlow : ∫ w in (0 : ℝ)..c⁻¹, (1 - min 1 (w * c)) = ∫ w in (0 : ℝ)..c⁻¹, (1 - c * w) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hinv.le] at hw
      rw [min_eq_right (by
        rw [mul_comm]
        calc c * w ≤ c * c⁻¹ := by gcongr; exact hw.2
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hc0)), mul_comm]
    have hhigh : ∫ w in (c⁻¹ : ℝ)..1, (1 - min 1 (w * c)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => ?_,
        intervalIntegral.integral_const, smul_zero]
      rw [Set.uIcc_of_le hinv1] at hw
      rw [min_eq_left (by
        rw [mul_comm]
        calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ (ne_of_gt hc0)).symm
          _ ≤ c * w := by gcongr; exact hw.1), sub_self]
    rw [hlow, hhigh, add_zero, integral_one_sub_mul, ite_eq_left ht, hc, ← Real.exp_neg, neg_neg]
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linarith [hmul]
  · have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [intervalIntegral.integral_congr (g := fun w => 1 - c * w) fun w hw => ?_,
      integral_one_sub_mul, ite_eq_right (not_le.2 ht)]
    · norm_num
    · rw [Set.uIcc_of_le zero_le_one] at hw
      rw [min_eq_right (by
        calc w * c ≤ 1 * 1 := by gcongr; exact hw.2
          _ = 1 := one_mul 1), mul_comm]

/-- **Logarithm of a ratio of uniform laws.** The image of the product of two
copies of the uniform law on `[0, 1]` under `(w, z) ↦ log (w / z)` is the Laplace law of location
`0` and scale `1`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1,
which states it for random variables and credits S. Kotz, T. J. Kozubowski and K. Podgórski,
*The Laplace Distribution and Generalizations*, Birkhäuser (2001). The proof is derived here:
for `t ≥ 0` the section `{z | log (w / z) ≤ t}` of the unit square has uniform mass
`1 - min 1 (w e^{-t})`, whose average over `w` is the Laplace distribution function. -/
theorem map_log_div_uniformIcc :
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) = laplaceMeasure 0 1 := by
  have := isProbabilityMeasure_uniformIcc
  have := isProbabilityMeasure_laplaceMeasure one_pos 0
  have hg : Measurable fun p : ℝ × ℝ => Real.log (p.1 / p.2) :=
    Real.measurable_log.comp (measurable_fst.div measurable_snd)
  have : IsProbabilityMeasure
      (((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).map
        fun p : ℝ × ℝ => Real.log (p.1 / p.2)) := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hg measurableSet_Iic, Measure.prod_apply (hg measurableSet_Iic),
    laplaceMeasure_one_Iic]
  have hae : ∀ᵐ w ∂(volume.restrict (Icc (0 : ℝ) 1)),
      (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk w ⁻¹' ((fun p : ℝ × ℝ =>
        Real.log (p.1 / p.2)) ⁻¹' Iic t)) = ENNReal.ofReal (1 - min 1 (w * Real.exp (-t))) := by
    have hnull : (volume.restrict (Icc (0 : ℝ) 1)) {(0 : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have hpos : ∀ᵐ w ∂(volume.restrict (Icc (0 : ℝ) 1)), w ≠ 0 := by
      rw [ae_iff]
      simp
    have hmem : ∀ᵐ w ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ w := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun w hw => hw.1
    filter_upwards [hpos, hmem] with w hw0 hw
    exact uniform_section t (lt_of_le_of_ne hw (Ne.symm hw0))
  rw [lintegral_congr_ae hae]
  have hmeasF : Measurable fun w : ℝ => 1 - min 1 (w * Real.exp (-t)) := by fun_prop
  have hnonneg : ∀ w : ℝ, 0 ≤ 1 - min 1 (w * Real.exp (-t)) := fun w => by
    have : min 1 (w * Real.exp (-t)) ≤ 1 := min_le_left _ _
    linarith
  have hint : Integrable (fun w : ℝ => 1 - min 1 (w * Real.exp (-t)))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine Integrable.mono' (integrable_const 1) hmeasF.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun w hw => ?_
    have hmin : 0 ≤ min 1 (w * Real.exp (-t)) :=
      le_min zero_le_one (mul_nonneg hw.1 (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w)]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg),
    integral_uniform_section]

/-- **Logarithm of a ratio of uniform random variables.** If `W` and `Z` are independent and
uniform on `[0, 1]`, then `log (W / Z)` has the Laplace law of location `0` and scale `1`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1,
which credits S. Kotz, T. J. Kozubowski and K. Podgórski, *The Laplace Distribution and
Generalizations*, Birkhäuser (2001). The proof is derived here, from
`map_log_div_uniformIcc`. -/
theorem hasLaw_log_div_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W Z : Ω → ℝ}
    (hW : HasLaw W (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hZ : HasLaw Z (volume.restrict (Icc (0 : ℝ) 1)) P) (hind : IndepFun W Z P) :
    HasLaw (fun ω => Real.log (W ω / Z ω)) (laplaceMeasure 0 1) P := by
  have := isProbabilityMeasure_uniformIcc
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hpair : HasLaw (fun ω => (W ω, Z ω))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) P := by
    refine ⟨hW.aemeasurable.prodMk hZ.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).1 hind,
      hW.map_eq, hZ.map_eq]
  have hlaw : HasLaw (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) (laplaceMeasure 0 1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    ⟨(Real.measurable_log.comp (measurable_fst.div measurable_snd)).aemeasurable,
      map_log_div_uniformIcc⟩
  exact hlaw.comp hpair

/-- **Laplace null of the largest absolute score.** Let `P` be a measure, `b > 0` and `n ≥ 1`.
Each part's distributional hypotheses make `P` a probability measure, which the source assumes;
this is derived here.

* If `W` and `Z` are independent and uniform on `[0, 1]`, then `D = log (W / Z)` has the Laplace
  law of location `0` and scale `1`.
* Let `X 0, …, X (n-1)` be independent random variables with the Laplace law of location `0`
  and scale `b`, and let `Y = max_i |X i|`. Then each `|X i|` has the exponential law of rate
  `1 / b`;
  `P(Y ≤ x) = (1 - e^{-x/b}) ^ n` for `x ≥ 0`; the law of `Y` has density
  `x ↦ (n / b) e^{-x/b} (1 - e^{-x/b}) ^ (n - 1)` on `x ≥ 0` and `0` below; and
  `P(Y > x) = 1 - (1 - e^{-x/b}) ^ n` for `x ≥ 0`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1 for
the law of `log (W / Z)`; Equations 3 to 5 for the law of `|X i|`; Equations 6 to 8 and
Theorem 2 for the distribution function and the density of the maximum, which Equation 2
defines; and the sentence after Equation 9 for the `p`-value `1 - F(x)`. The source applies the
last part to the `n = 2m` scores of the subsequences overlapping a variant on both strands,
which it treats as independent; independence is a hypothesis here. -/
theorem laplace_null_of_max_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    (∀ W Z : Ω → ℝ, HasLaw W (volume.restrict (Icc (0 : ℝ) 1)) P →
        HasLaw Z (volume.restrict (Icc (0 : ℝ) 1)) P → IndepFun W Z P →
        HasLaw (fun ω => Real.log (W ω / Z ω)) (laplaceMeasure 0 1) P) ∧
      ∀ X : Fin n → Ω → ℝ, (∀ i, HasLaw (X i) (laplaceMeasure 0 b) P) → iIndepFun X P →
        (∀ i, HasLaw (fun ω => |X i ω|) (expMeasure b⁻¹) P) ∧
        (∀ x : ℝ, 0 ≤ x → P.real {ω | ⨆ i, |X i ω| ≤ x} = (1 - Real.exp (-x / b)) ^ n) ∧
        P.map (fun ω => ⨆ i, |X i ω|) = volume.withDensity (fun x => ENNReal.ofReal
          (if 0 ≤ x then (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1)
            else 0)) ∧
        ∀ x : ℝ, 0 ≤ x → P.real {ω | x < ⨆ i, |X i ω|} = 1 - (1 - Real.exp (-x / b)) ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  refine ⟨fun W Z hW hZ hind => hasLaw_log_div_of_uniform hW hZ hind,
    fun X hX hind => ⟨fun i => hasLaw_abs_of_hasLaw_laplaceMeasure hb (hX i),
      fun x hx => measureReal_iSup_abs_le hb hn hX hind hx, ?_, fun x hx => ?_⟩⟩
  · -- The Laplace law of `X 0` makes `P` a probability measure.
    have : IsProbabilityMeasure P :=
      (hX ⟨0, hn⟩).isProbabilityMeasure_iff.2 (isProbabilityMeasure_laplaceMeasure hb 0)
    have hY : AEMeasurable (fun ω => ⨆ i, |X i ω|) P :=
      AEMeasurable.iSup fun i =>
        (continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable)
    have hnonneg : ∀ ω, 0 ≤ ⨆ i, |X i ω| := fun ω =>
      le_trans (abs_nonneg (X (Classical.arbitrary (Fin n)) ω))
        (le_ciSup (Set.finite_range fun i => |X i ω|).bddAbove (Classical.arbitrary (Fin n)))
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply₀ hY measurableSet_Iic.nullMeasurableSet,
      show (fun x : ℝ => ENNReal.ofReal (if 0 ≤ x then (n : ℝ) / b * Real.exp (-x / b) *
          (1 - Real.exp (-x / b)) ^ (n - 1) else 0)) =
        fun x => ENNReal.ofReal (maxAbsDensity b n x) from rfl,
      withDensity_maxAbsDensity_Iic hb hn.ne' t]
    rcases le_or_gt 0 t with ht | ht
    · rw [ite_eq_left ht, ← ofReal_measureReal (measure_ne_top _ _)]
      congr 1
      exact measureReal_iSup_abs_le hb hn hX hind ht
    · have hempty : (fun ω => ⨆ i, |X i ω|) ⁻¹' Iic t = (∅ : Set Ω) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le ht (hnonneg ω)
      rw [hempty, measure_empty, ite_eq_right (not_le.2 ht), ENNReal.ofReal_zero]
  · have : IsProbabilityMeasure P :=
      (hX ⟨0, hn⟩).isProbabilityMeasure_iff.2 (isProbabilityMeasure_laplaceMeasure hb 0)
    have hY : AEMeasurable (fun ω => ⨆ i, |X i ω|) P :=
      AEMeasurable.iSup fun i =>
        (continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable)
    have hcompl : {ω | x < ⨆ i, |X i ω|} = {ω | ⨆ i, |X i ω| ≤ x}ᶜ := by
      ext ω
      simp [not_le]
    have hnm : NullMeasurableSet {ω | ⨆ i, |X i ω| ≤ x} P :=
      hY.nullMeasurableSet_preimage (measurableSet_Iic (a := x))
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm,
      measureReal_iSup_abs_le hb hn hX hind hx]

end ProbabilityTheory
