/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.ExposureMapping
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Expected exposure effects under misspecified exposure mappings

An exposure label need not determine a unit's outcome. We take the set average of its
assignment-level outcomes on the fiber of the label. On a measurable fiber of positive design
mass where the outcome is integrable, this is the mean conditional on that unit's exposure.

Consider a nonempty finite population and a countable assignment space with measurable
singletons. If each of two labels has positive probability for every unit and each unit's
outcome is integrable on both fibers, the difference of the observed Horvitz–Thompson totals
divided by population size is unbiased for the population mean of the conditional contrasts.
That effect can change with the design even when the labels and outcomes stay fixed.

## Reference

Fredrik Sävje, *Causal inference with misspecified exposure mappings: separating definitions
and assumptions*, <https://doi.org/10.1093/biomet/asad019>. Definitions 1–2 and §5.1; see also
[Lemma S4, p. 61 of the preprint with supplement](https://arxiv.org/pdf/2103.06471v2#page=61).
-/

@[expose] public section

namespace MathlibExt.Probability.Causality

open MeasureTheory

/-- The set average of unit `i`'s assignment-level outcomes on `{z | e i z = d}` under
`p.toMeasure`. When the fiber is measurable, has positive design mass, and the outcome is
integrable there, this is the design mean conditional on exposure `d`. The set average is zero
on a null fiber or for a nonintegrable outcome on the fiber; its null-fiber value is not the
off-design arithmetic mean of Sävje's supplement §S4 (p. 52). -/
noncomputable def expectedExposureOutcome {α Ω Δ : Type*} [MeasurableSpace Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) : ℝ :=
  ⨍ z in {z | e i z = d}, yr i z ∂p.toMeasure

/-- Unit `i`'s outcome at assignment `z` minus its set average on the fiber of the realized
label `e i z`. When that fiber is measurable, has positive design mass, and the outcome is
integrable there, the subtracted value is the conditional mean in Sävje's Definition 2.
Otherwise the formula still uses the totalized set average. The error need not vanish on support. -/
noncomputable def exposureSpecificationError {α Ω Δ : Type*} [MeasurableSpace Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (z : Ω) : ℝ :=
  yr i z - expectedExposureOutcome e p yr i (e i z)

/-- The mean, over a nonempty finite population, of the difference between each unit's
set averages at labels `a` and `b`. If both fibers for every unit are measurable, have positive
design mass, and have integrable outcomes, this is Sävje's expected exposure effect (Definition
1). The formula otherwise still uses the totalized set averages. -/
noncomputable def expectedExposureEffect {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace Ω] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (a b : Δ) : ℝ :=
  (∑ i, (expectedExposureOutcome e p yr i a - expectedExposureOutcome e p yr i b)) /
    (Fintype.card α : ℝ)

/-- On a countable assignment space with measurable singletons, if unit `i`'s outcome is
integrable on the fiber of `d`, its specification error integrates to zero over that fiber.
No positive-mass assumption is needed for this integral identity; it is not a pointwise claim. -/
theorem setIntegral_exposureSpecificationError {α Ω Δ : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ)
    (hy : IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    ∫ z in {z | e i z = d}, exposureSpecificationError e p yr i z ∂p.toMeasure = 0 := by
  have hm : MeasurableSet {z | e i z = d} := (Set.to_countable _).measurableSet
  calc
    _ = ∫ z in {z | e i z = d}, yr i z - expectedExposureOutcome e p yr i d ∂p.toMeasure := by
      apply setIntegral_congr_fun hm
      intro z hz
      change e i z = d at hz
      rw [exposureSpecificationError, hz]
    _ = 0 := by
      rw [integral_sub hy (integrable_const _), expectedExposureOutcome, setIntegral_setAverage,
        sub_self]

/-- For a finite population and an assignment space with measurable singletons, the
exposure probability of `d` for `i` equals the real design measure of its fiber. The assignment
space itself need not be finite or countable. -/
theorem exposureProbability_eq_measureReal {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (i : α) (d : Δ) :
    exposureProbability e p i d = p.toMeasure.real {z | e i z = d} := by
  let q := p.map (exposedSet e d)
  have hpre : (exposedSet e d) ⁻¹' {s : Finset α | i ∈ s} = {z | e i z = d} := by
    ext z
    simp [exposedSet]
  rw [measureReal_def, p.toMeasure_apply_eq_toOuterMeasure, ← hpre,
    ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  change (∑ s : Finset α, if i ∈ s then (q s).toReal else 0) =
    (∑ s : Finset α, {t : Finset α | i ∈ t}.indicator q s).toReal
  rw [ENNReal.toReal_sum (fun s _ => ?_)]
  · apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [Set.indicator, h]
  · by_cases h : i ∈ s <;> simp [Set.indicator, h, q.apply_ne_top]

/-- For a finite population and an assignment space with measurable singletons, the set
integral of unit `i`'s outcome on the fiber of `d` equals its exposure probability times its
set average. This totalized integral identity needs neither positivity nor integrability. -/
theorem setIntegral_eq_exposureProbability_mul {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) :
    ∫ z in {z | e i z = d}, yr i z ∂p.toMeasure =
      exposureProbability e p i d * expectedExposureOutcome e p yr i d := by
  rw [exposureProbability_eq_measureReal]
  exact (measure_smul_setAverage (yr i) (measure_ne_top _ _)).symm

/-- For a finite population and a finite assignment space with measurable singletons,
the exposure set average is the sum of outcomes on the fiber weighted by assignment mass, divided
by the exposure probability. At positive mass this is the conditional mean; at zero mass both
sides are zero by convention. -/
theorem expectedExposureOutcome_eq_sum_div {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ω] [DecidableEq Δ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) :
    expectedExposureOutcome e p yr i d =
      (∑ z, if e i z = d then (p z).toReal * yr i z else 0) / exposureProbability e p i d := by
  rw [expectedExposureOutcome, setAverage_eq, ← exposureProbability_eq_measureReal,
    ← integral_indicator (Set.to_countable _).measurableSet, PMF.integral_eq_sum]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_zero, div_eq_inv_mul]

private theorem exposureHTTotal_eq_sum_indicator {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ) (z : Ω) :
    exposureHTTotal e p yr d z = ∑ i,
      {w | e i w = d}.indicator (yr i) z / exposureProbability e p i d := by
  simp only [exposureHTTotal, exposedSet, Finset.sum_filter, Set.indicator_apply,
    Set.mem_ofPred_eq, ite_div, zero_div]

/-- For a finite population and a countable assignment space with measurable singletons,
the observed HT total at `d` is integrable if every unit's outcome is integrable on its own
fiber at `d`. No positivity or integrability at other exposures is required. -/
theorem integrable_exposureHTTotal {α Ω Δ : Type*} [Fintype α] [DecidableEq α] [DecidableEq Δ]
    [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ)
    (hy : ∀ i, IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    Integrable (exposureHTTotal e p yr d) p.toMeasure := by
  rw [funext (exposureHTTotal_eq_sum_indicator e p yr d)]
  exact integrable_finsetSum _ fun i _ =>
    ((hy i).integrable_indicator (Set.to_countable _).measurableSet).div_const _

/-- For a finite population and a countable assignment space with measurable singletons,
the observed HT total at `d` is unbiased for the sum of the conditional exposure outcomes if
**every unit** has positive probability of `d` and an integrable outcome on its fiber at `d`.
Outcomes need not agree among assignments giving the same exposure. -/
theorem integral_exposureHTTotal_eq_sum_expectedExposureOutcome {α Ω Δ : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (d : Δ)
    (hpos : ∀ i, 0 < exposureProbability e p i d)
    (hy : ∀ i, IntegrableOn (yr i) {z | e i z = d} p.toMeasure) :
    ∫ z, exposureHTTotal e p yr d z ∂p.toMeasure = ∑ i, expectedExposureOutcome e p yr i d := by
  simp_rw [exposureHTTotal_eq_sum_indicator]
  rw [integral_finsetSum _ (fun i _ =>
    ((hy i).integrable_indicator (Set.to_countable _).measurableSet).div_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_div, integral_indicator (Set.to_countable _).measurableSet,
    setIntegral_eq_exposureProbability_mul, mul_div_cancel_left₀ _ (hpos i).ne']

/-- **Unbiasedness under misspecification** (Sävje, §5.1; supplementary Lemma S4). For a
nonempty finite population and a countable assignment space with measurable singletons, assume
that both labels have positive probability for every unit and its outcome is integrable on each
of the two fibers. The difference of observed HT totals divided by population size is then
unbiased for the mean across units of the two conditional outcomes' difference. -/
theorem integral_exposureHTTotal_contrast {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b)
    (hya : ∀ i, IntegrableOn (yr i) {z | e i z = a} p.toMeasure)
    (hyb : ∀ i, IntegrableOn (yr i) {z | e i z = b} p.toMeasure) :
    ∫ z, (exposureHTTotal e p yr a z - exposureHTTotal e p yr b z) / (Fintype.card α : ℝ)
      ∂p.toMeasure = expectedExposureEffect e p yr a b := by
  rw [integral_div, integral_sub (integrable_exposureHTTotal e p yr a hya)
    (integrable_exposureHTTotal e p yr b hyb),
    integral_exposureHTTotal_eq_sum_expectedExposureOutcome e p yr a ha hya,
    integral_exposureHTTotal_eq_sum_expectedExposureOutcome e p yr b hb hyb,
    expectedExposureEffect, Finset.sum_sub_distrib]

/-- For a finite population and a countable assignment space with measurable singletons,
suppose unit `i` has positive probability of `d` and its outcome is `v` at every supported
assignment giving it `d`. Its conditional exposure outcome is then `v`, regardless of the
outcomes off support. -/
theorem expectedExposureOutcome_eq_of_consistent {α Ω Δ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : α → Ω → Δ)
    (p : PMF Ω) (yr : α → Ω → ℝ) (i : α) (d : Δ) (v : ℝ)
    (hpos : 0 < exposureProbability e p i d)
    (hy : ∀ z, p z ≠ 0 → e i z = d → yr i z = v) :
    expectedExposureOutcome e p yr i d = v := by
  have hs : ∀ᵐ z ∂p.toMeasure, z ∈ p.support := by
    rw [← p.restrict_toMeasure_support]
    exact ae_restrict_mem p.support_countable.measurableSet
  rw [exposureProbability_eq_measureReal] at hpos
  calc
    _ = ⨍ _ in {z | e i z = d}, v ∂p.toMeasure := by
      apply setAverage_congr_fun (Set.to_countable _).measurableSet
      filter_upwards [hs] with z hz he
      exact hy z ((p.mem_support_iff z).mp hz) he
    _ = v := setAverage_const ((measureReal_ne_zero_iff).mp hpos.ne') (measure_ne_top _ _) v

/-- For a nonempty finite population and a countable assignment space with measurable
singletons, suppose the observed outcomes agree with fixed exposure potentials on the design
support. If both compared exposures have positive probability for every unit, the expected
exposure effect is the population mean of the fixed-potential differences. -/
theorem expectedExposureEffect_of_consistent {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (y : α → Δ → ℝ)
    (hy : ∀ i z, p z ≠ 0 → yr i z = y i (e i z)) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b) :
    expectedExposureEffect e p yr a b = (∑ i, (y i a - y i b)) / (Fintype.card α : ℝ) := by
  have recover (i : α) (d : Δ) (hd : 0 < exposureProbability e p i d) :
      expectedExposureOutcome e p yr i d = y i d :=
    expectedExposureOutcome_eq_of_consistent e p yr i d _ hd fun z hz he => he ▸ hy i z hz
  simp only [expectedExposureEffect, fun i => recover i a (ha i), fun i => recover i b (hb i)]

/-- For a nonempty finite population and a countable assignment space with measurable
singletons, suppose each unit's outcome is constant across all assignments with the same exposure.
If both compared exposures have positive probability for every unit, the expected exposure effect
is the population mean of the differences of the design-free `exposurePotential` values. -/
theorem expectedExposureEffect_of_sufficient {α Ω Δ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (h : ExposureSufficiency e yr) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a) (hb : ∀ i, 0 < exposureProbability e p i b) :
    expectedExposureEffect e p yr a b =
      (∑ i, (exposurePotential e yr i a - exposurePotential e yr i b)) / (Fintype.card α : ℝ) :=
  expectedExposureEffect_of_consistent e p yr _
    (fun i z _ => exposurePotential_factorization e yr h i z) a b ha hb

end MathlibExt.Probability.Causality
