/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.MaximalThresholdedKendallTau
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Concentration.Bernstein
import MathlibExt.Probability.Quantile

public section

/-!
# Optimal detection boundary for signal-level colocalization

`WantedExt.Biology.OptimalDetectionBoundaryWanted.optimal_detection_boundary` proves
consistency of the maximal thresholded Kendall test above the detection rate and a
matching lower bound for level tests. The consistency proof controls empirical counts
on upper rectangles. The lower bound conditions a product law on avoiding one of a
family of disjoint rectangles.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.OptimalDetectionBoundaryWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Statistics
open scoped Topology

def jointCDF (μ : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  μ.real {p | p.1 ≤ x ∧ p.2 ≤ y}

def regularLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    Continuous (cdf (μ.map Prod.fst)) ∧ Continuous (cdf (μ.map Prod.snd))

def nullLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, jointCDF μ x y = cdf (μ.map Prod.fst) x * cdf (μ.map Prod.snd) y

def signalMass (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : ℝ :=
  μ.real {p | η.1 < p.1 ∧ η.2 < p.2}

def signalLaw (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  cond μ {p | η.1 < p.1 ∧ η.2 < p.2}

def signalTau (μ : Measure (ℝ × ℝ)) (η : ℝ × ℝ) : ℝ :=
  kendallTau (signalLaw μ η)

def alternativeLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ η : ℝ × ℝ, 0 < signalMass μ η ∧
    (∀ x y : ℝ, cdf ((signalLaw μ η).map Prod.fst) x *
      cdf ((signalLaw μ η).map Prod.snd) y ≤ jointCDF (signalLaw μ η) x y) ∧
    ∃ x y : ℝ, cdf ((signalLaw μ η).map Prod.fst) x *
      cdf ((signalLaw μ η).map Prod.snd) y < jointCDF (signalLaw μ η) x y

def signalStrength (μ : Measure (ℝ × ℝ)) (S : Set (ℝ × ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ η ∈ S, r = signalMass μ η * signalTau μ η ^ 2}

def consistencyThresholds (μ : Measure (ℝ × ℝ)) (δ : ℝ) : Set (ℝ × ℝ) :=
  {η | 0 < signalMass μ η ∧ 0 < signalTau μ η ∧
    1 / 2 + δ ≤ cdf (μ.map Prod.fst) η.1 ∧
    1 / 2 + δ ≤ cdf (μ.map Prod.snd) η.2}

def detectionRate (n : ℕ) : ℝ :=
  Real.log (Real.log (n : ℝ)) / (n : ℝ)

def nullQuantile (α : ℝ) (n : ℕ) (q : WithBot ℝ) : Prop :=
  ∀ μ : Measure (ℝ × ℝ), regularLaw μ → nullLaw μ →
    1 - α ≤ (Measure.pi fun _ : Fin n => μ).real
      {x | maximalThresholdedKendall (List.ofFn x) ≤ q} ∧
    ∀ r : WithBot ℝ, r < q →
      (Measure.pi fun _ : Fin n => μ).real
        {x | maximalThresholdedKendall (List.ofFn x) ≤ r} < 1 - α

def levelTest (α : ℝ) (ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ) : Prop :=
  (∀ n, Measurable (ψ n)) ∧ (∀ n x, ψ n x ∈ Set.Icc 0 1) ∧
    ∀ (n : ℕ) (μ : Measure (ℝ × ℝ)), regularLaw μ → nullLaw μ →
      (∫ x, ψ n x ∂(Measure.pi fun _ : Fin n => μ)) ≤ α

open Set
open scoped ENNReal

private abbrev Point := ℝ × ℝ

private def unitLaw : Measure ℝ := volume.restrict (Ioc (-1) 0)

private instance unitProb : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ioc]

private def base : Measure Point := unitLaw.prod unitLaw

private instance baseProb : IsProbabilityMeasure base := by unfold base; infer_instance

private theorem regular_of_ac {μ : Measure Point} [IsProbabilityMeasure μ] (h : μ ≪ base) :
    regularLaw μ := by
  have aux (f : Point → ℝ) (hf : Measurable f) (he : base.map f = unitLaw) :
      Continuous (cdf (μ.map f)) := by
    have h' := h.map hf
    rw [he] at h'
    rw [continuous_iff_continuousAt]
    intro x
    apply (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ _).mpr
    apply h'
    simp [unitLaw]
  exact ⟨inferInstance, aux _ measurable_fst (by simp [base, Measure.map_fst_prod]),
    aux _ measurable_snd (by simp [base, Measure.map_snd_prod])⟩

private theorem base_null : nullLaw base := by
  intro x y
  change base.real (Iic x ×ˢ Iic y) = _
  rw [base, measureReal_prod_prod]
  simp [Measure.map_fst_prod, Measure.map_snd_prod, cdf_eq_real]

private abbrev low (a : ℝ) := Ioc (-(2 * a)) (-a)
private abbrev high (a : ℝ) := Ioi (-a)

private theorem low_mass {a : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1) :
    unitLaw.real (low a) = a := by
  rw [unitLaw, measureReal_restrict_apply (show MeasurableSet (low a) from measurableSet_Ioc),
    inter_eq_self_of_subset_left (show low a ⊆ Ioc (-1) 0 from
      Ioc_subset_Ioc (by linarith) (by linarith)), low, Real.volume_real_Ioc]
  exact max_eq_left (by linarith) |>.trans (by ring)

private theorem high_mass {a : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1) :
    unitLaw.real (high a) = a := by
  have he : high a ∩ Ioc (-1 : ℝ) 0 = Ioc (-a) 0 := by
    ext z
    simp only [high, mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
  rw [unitLaw, measureReal_restrict_apply (show MeasurableSet (high a) from measurableSet_Ioi),
    he, Real.volume_real_Ioc]
  simp [ha.le]

private theorem sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private def score (z : Point × Point) :=
  Real.sign (z.1.1 - z.2.1) * Real.sign (z.1.2 - z.2.2)

private theorem score_bound (z : Point × Point) : ‖score z‖ ≤ 1 := by
  unfold score
  rcases Real.sign_apply_eq (z.1.1 - z.2.1) with h | h | h <;>
    rcases Real.sign_apply_eq (z.1.2 - z.2.2) with k | k | k <;> simp [h, k]

private theorem score_int (μ : Measure (Point × Point)) [IsFiniteMeasure μ] :
    Integrable score μ := by
  apply Integrable.of_bound _ 1 (Eventually.of_forall score_bound)
  exact ((sign_meas.comp (measurable_fst.fst.sub measurable_snd.fst)).mul
    (sign_meas.comp (measurable_fst.snd.sub measurable_snd.snd))).aestronglyMeasurable

private def cross (μ ν : Measure Point) : ℝ := ∫ z, score z ∂μ.prod ν

private theorem tau_eq (μ : Measure Point) [IsFiniteMeasure μ] :
    kendallTau μ = cross μ μ :=
  (measurePreserving_finTwoArrow μ).integral_comp
    MeasurableEquiv.finTwoArrow.measurableEmbedding score

private theorem cross_add (μ ν ρ : Measure Point)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    cross (μ + ν) ρ = cross μ ρ + cross ν ρ := by
  unfold cross
  rw [Measure.add_prod, integral_add_measure (score_int _) (score_int _)]

private theorem cross_comm (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    cross μ ν = cross ν μ := by
  unfold cross
  rw [integral_prod_symm _ (score_int _), integral_prod _ (score_int _)]
  congr 1
  funext y
  congr 1
  funext x
  unfold score
  dsimp only
  rw [← neg_sub y.1 x.1, ← neg_sub y.2 x.2, Real.sign_neg, Real.sign_neg, neg_mul_neg]

private def compareMass (μ ν : Measure ℝ) :=
  ∫ x, ∫ y, Real.sign (x - y) ∂ν ∂μ

private theorem compare_self (μ : Measure ℝ) [IsFiniteMeasure μ] :
    compareMass μ μ = 0 := by
  have hi : Integrable (Function.uncurry fun x y => Real.sign (x - y)) (μ.prod μ) := by
    apply Integrable.of_bound (sign_meas.comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable 1
    filter_upwards with z
    change ‖Real.sign (z.1 - z.2)‖ ≤ 1
    rcases Real.sign_apply_eq (z.1 - z.2) with h | h | h <;> simp [h]
  have he := integral_integral_swap hi
  have hneg (x y : ℝ) : Real.sign (x - y) = -Real.sign (y - x) := by
    rw [← Real.sign_neg, neg_sub]
  conv_rhs at he =>
    enter [2, x, 2, y]
    rw [hneg]
  simp only [integral_neg] at he
  unfold compareMass
  linarith

private theorem cross_prod (μ ν ρ σ : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    cross (μ.prod ν) (ρ.prod σ) = compareMass μ ρ * compareMass ν σ := by
  rw [cross, integral_prod _ (score_int _)]
  have h (x : Point) := integral_prod_mul (μ := ρ) (ν := σ)
    (fun y => Real.sign (x.1 - y)) (fun y => Real.sign (x.2 - y))
  simp only [score, h]
  exact integral_prod_mul (fun x => ∫ y, Real.sign (x - y) ∂ρ)
    (fun x => ∫ y, Real.sign (x - y) ∂σ)

private theorem compare_low_high {a : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1) :
    compareMass (unitLaw.restrict (low a)) (unitLaw.restrict (high a)) = -(a * a) := by
  unfold compareMass
  trans ∫ _ in low a, ∫ _ in high a, (-1 : ℝ) ∂unitLaw ∂unitLaw
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_lt hx.2 hy))
  · simp [low_mass ha ha', high_mass ha ha']

private def hole (a b : ℝ) := low a ×ˢ high b
private def region (a b : ℝ) := (hole a b)ᶜ ∩ (Ioi (-(2 * a)) ×ˢ Ioi (-(2 * b)))

private theorem hole_ms (a b : ℝ) : MeasurableSet (hole a b) :=
  measurableSet_Ioc.prod measurableSet_Ioi

private theorem region_ms (a b : ℝ) : MeasurableSet (region a b) :=
  (hole_ms a b).compl.inter (measurableSet_Ioi.prod measurableSet_Ioi)

private theorem region_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    base.restrict (region a b) =
      (unitLaw.restrict (low a)).prod (unitLaw.restrict (low b)) +
      (unitLaw.restrict (high a)).prod (unitLaw.restrict (low b)) +
      (unitLaw.restrict (high a)).prod (unitLaw.restrict (high b)) := by
  have he : region a b =
      (low a ×ˢ low b) ∪ (high a ×ˢ low b) ∪ (high a ×ˢ high b) := by
    ext ⟨x,y⟩
    simp only [region, hole, low, high, mem_inter_iff, mem_compl_iff, mem_prod,
      mem_Ioc, mem_Ioi, mem_union]
    grind
  rw [he, base, Measure.restrict_union _ (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.restrict_union _ (measurableSet_Ioi.prod measurableSet_Ioc),
    Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  all_goals
    rw [disjoint_left]
    simp only [low, high, mem_union, mem_prod, mem_Ioc, mem_Ioi]
    grind

private theorem restrict_univ (s : Set ℝ) :
    (unitLaw.restrict s).real univ = unitLaw.real s := by
  rw [Measure.real_def, Measure.restrict_apply_univ, Measure.real_def]

private theorem area {a b : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hb : 0 < b) (hb' : 2 * b ≤ 1) :
    base.real (region a b) = 3 * a * b := by
  have hu (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (μ.prod ν).real univ = μ.real univ * ν.real univ := by
    simpa using (measureReal_prod_prod (μ := μ) (ν := ν) univ univ)
  rw [Measure.real_def, ← Measure.restrict_apply_univ, ← Measure.real_def, region_split ha hb,
    measureReal_add_apply, measureReal_add_apply, hu, hu, hu]
  simp only [restrict_univ, low_mass ha ha', low_mass hb hb', high_mass ha ha', high_mass hb hb']
  ring

private theorem cross_sum (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    cross (μ + ν) (μ + ν) = cross μ μ + 2 * cross μ ν + cross ν ν := by
  rw [cross_add, cross_comm μ (μ + ν), cross_comm ν (μ + ν), cross_add, cross_add, cross_comm ν μ]
  ring

private theorem region_tau {a b : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hb : 0 < b) (hb' : 2 * b ≤ 1) :
    kendallTau (cond base (region a b)) = 2 / 9 := by
  have hi : base (region a b) ≠ 0 := by
    intro he
    have h := area ha ha' hb hb'
    rw [Measure.real_def, he, ENNReal.toReal_zero] at h
    exact (by positivity : 0 < 3 * a * b).ne h
  have := cond_isProbabilityMeasure hi
  rw [tau_eq, cross, integral_prod _ (score_int _)]
  unfold ProbabilityTheory.cond
  simp only [integral_smul_measure, smul_eq_mul, integral_const_mul, ENNReal.toReal_inv]
  rw [← integral_prod score (score_int _)]
  change (base.real (region a b))⁻¹ * ((base.real (region a b))⁻¹ *
    cross (base.restrict (region a b)) (base.restrict (region a b))) = _
  rw [area ha ha' hb hb', region_split ha hb, cross_sum, cross_sum, cross_add]
  simp only [cross_prod, compare_self, compare_low_high ha ha', compare_low_high hb hb']
  field_simp
  ring

private def gap (a x : ℝ) :=
  (unitLaw.restrict (low a)).real (Iic x) - (unitLaw.restrict (high a)).real (Iic x)

private theorem gap_at {a : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1) : gap a (-a) = a := by
  rw [gap, measureReal_restrict_apply measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iic,
    inter_eq_self_of_subset_right (show low a ⊆ Iic (-a) from fun _ h => h.2),
    high, Iic_inter_Ioi, Ioc_self, measureReal_empty, sub_zero, low_mass ha ha']

private theorem gap_nonneg {a : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1) (x : ℝ) :
    0 ≤ gap a x := by
  rw [gap, sub_nonneg, measureReal_restrict_apply measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iic]
  rcases le_total x (-a) with hx | hx
  · have he : Iic x ∩ high a = ∅ := by
      exact eq_empty_of_forall_notMem fun z h => (not_lt.mpr (le_trans h.1 hx)) h.2
    rw [he, measureReal_empty]
    exact measureReal_nonneg
  · rw [inter_eq_self_of_subset_right (show low a ⊆ Iic x from
      fun _ h => le_trans h.2 hx), low_mass ha ha']
    exact (measureReal_mono inter_subset_right).trans_eq (high_mass ha ha')

private theorem region_gap {a b : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hb : 0 < b) (hb' : 2 * b ≤ 1) (x y : ℝ) :
    let ν := cond base (region a b)
    jointCDF ν x y - cdf (ν.map Prod.fst) x * cdf (ν.map Prod.snd) y =
      gap a x * gap b y / (9 * a * b) := by
  intro ν
  have hi : base (region a b) ≠ 0 := by
    intro he
    have h := area ha ha' hb hb'
    rw [Measure.real_def, he, ENNReal.toReal_zero] at h
    exact (by positivity : 0 < 3 * a * b).ne h
  have hp : IsProbabilityMeasure ν := cond_isProbabilityMeasure hi
  have val (s t : Set ℝ) : ν.real (s ×ˢ t) =
      (3 * a * b)⁻¹ *
        ((unitLaw.restrict (low a)).real s * (unitLaw.restrict (low b)).real t +
         (unitLaw.restrict (high a)).real s * (unitLaw.restrict (low b)).real t +
         (unitLaw.restrict (high a)).real s * (unitLaw.restrict (high b)).real t) := by
    unfold ν ProbabilityTheory.cond
    rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real_def, area ha ha' hb hb', ← Measure.real_def,
      region_split ha hb, measureReal_add_apply, measureReal_add_apply,
      measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod]
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply measurable_fst measurableSet_Iic,
    map_measureReal_apply measurable_snd measurableSet_Iic]
  have ex : Prod.fst ⁻¹' Iic x = Iic x ×ˢ (univ : Set ℝ) := by ext; simp
  have ey : Prod.snd ⁻¹' Iic y = (univ : Set ℝ) ×ˢ Iic y := by ext; simp
  change ν.real (Iic x ×ˢ Iic y) - _ = _
  rw [ex, ey, val, val, val]
  simp only [restrict_univ, low_mass ha ha', low_mass hb hb', high_mass ha ha',
    high_mass hb hb', gap]
  field_simp
  ring

private theorem tau_le_one {μ : Measure Point} [IsProbabilityMeasure μ] :
    |kendallTau μ| ≤ 1 := by
  rw [tau_eq, cross, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ.prod μ)
    (Eventually.of_forall score_bound)

private theorem strength_ge {μ : Measure Point} [IsProbabilityMeasure μ]
    {η : Point} (hη : 0 < signalMass μ η) :
    signalMass μ η * signalTau μ η ^ 2 ≤ signalStrength μ {t | 0 < signalMass μ t} := by
  apply le_csSup _ (show ∃ t ∈ {t | 0 < signalMass μ t},
    signalMass μ η * signalTau μ η ^ 2 = signalMass μ t * signalTau μ t ^ 2 from ⟨η, hη, rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change 0 < signalMass μ t at ht
  have h : IsProbabilityMeasure (signalLaw μ t) := by
    apply cond_isProbabilityMeasure
    intro he
    rw [signalMass, Measure.real_def, he, ENNReal.toReal_zero] at ht
    exact lt_irrefl _ ht
  have hb : signalTau μ t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) tau_le_one
  have hm : signalMass μ t ≤ 1 := by
    unfold signalMass
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  exact (mul_le_mul hm hb (sq_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem hole_area {a b : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hb : 0 < b) (hb' : 2 * b ≤ 1) : base.real (hole a b) = a * b := by
  rw [base, hole, measureReal_prod_prod, low_mass ha ha', high_mass hb hb']

private theorem single_alt {a b : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ 1)
    (hb : 0 < b) (hb' : 2 * b ≤ 1) :
    let μ := cond base (hole a b)ᶜ
    regularLaw μ ∧ alternativeLaw μ ∧
      a * b / 9 ≤ signalStrength μ {t | 0 < signalMass μ t} := by
  intro μ
  have hsize : 0 < 1 - a * b := by nlinarith
  have hc : base.real (hole a b)ᶜ = 1 - a * b := by
    rw [measureReal_compl (hole_ms a b), hole_area ha ha' hb hb']
    simp
  have hp : IsProbabilityMeasure μ := by
    apply cond_isProbabilityMeasure
    intro he
    rw [Measure.real_def, he, ENNReal.toReal_zero] at hc
    exact hsize.ne hc
  let t : Point := (-(2 * a), -(2 * b))
  have hm : signalMass μ t = (1 - a * b)⁻¹ * (3 * a * b) := by
    rw [signalMass, Measure.real_def, cond_apply (hole_ms a b).compl, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real_def, hc]
    rw [← area ha ha' hb hb']
    rfl
  have hpos : 0 < signalMass μ t := by rw [hm]; positivity
  have hl : signalLaw μ t = cond base (region a b) :=
    cond_cond_eq_cond_inter (hole_ms a b).compl (measurableSet_Ioi.prod measurableSet_Ioi) _
  refine ⟨regular_of_ac cond_absolutelyContinuous, ⟨t, hpos, ?_, -a, -b, ?_⟩, ?_⟩
  · intro x y
    rw [hl, ← sub_nonneg, region_gap ha ha' hb hb']
    exact div_nonneg (mul_nonneg (gap_nonneg ha ha' x) (gap_nonneg hb hb' y)) (by positivity)
  · rw [hl, ← sub_pos, region_gap ha ha' hb hb', gap_at ha ha', gap_at hb hb']
    positivity
  · apply le_trans _ (strength_ge hpos)
    rw [hm, signalTau, hl, region_tau ha ha' hb hb', inv_mul_eq_div]
    field_simp
    nlinarith

private abbrev samples (n : ℕ) (μ : Measure Point) := Measure.pi fun _ : Fin n => μ
private abbrev avoid (n : ℕ) (s : Set Point) := univ.pi fun _ : Fin n => sᶜ

private theorem iid_cond (n : ℕ) (s : Set Point) (hs : MeasurableSet s) (h : base sᶜ ≠ 0) :
    samples n (cond base sᶜ) = cond (samples n base) (avoid n s) := by
  have := cond_isProbabilityMeasure h
  apply Measure.pi_eq
  intro t _
  rw [cond_apply (MeasurableSet.univ_pi fun _ => hs.compl)]
  unfold samples
  rw [← pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  simp only [cond_apply hs.compl, Finset.prod_mul_distrib, Finset.prod_const,
    ENNReal.inv_pow]

private theorem avoid_prob (n : ℕ) (s : Set Point) (hs : MeasurableSet s) :
    (samples n base).real (avoid n s) = (1 - base.real s) ^ n := by
  rw [Measure.real_def, samples, avoid, Measure.pi_pi]
  simp [ENNReal.toReal_pow, ← Measure.real_def, measureReal_compl hs]

private theorem many_events {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (A : Fin m → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    {p : ℝ} (hp : 0 < p) (hm : 0 < m) (hval : ∀ i, P.real (A i) = p)
    (hpair : ∀ i j, i ≠ j → P.real (A i ∩ A j) ≤ p * p)
    (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) :
    ∃ i, (∫ x, f x ∂cond P (A i)) ≤ (∫ x, f x ∂P) + (Real.sqrt (m * p))⁻¹ := by
  classical
  let g (i : Fin m) : Ω → ℝ := (A i).indicator 1
  let S (x : Ω) := ∑ i, g i x
  let d := m * p
  have hd : 0 < d := by unfold d; positivity
  have hi (i) : Integrable (g i) P := (integrable_const (1 : ℝ)).indicator (hA i)
  have he (i) : ∫ x, g i x ∂P = p := (integral_indicator_one (hA i)).trans (hval i)
  have hij (i j) : (fun x => g i x * g j x) = (A i ∩ A j).indicator (1 : Ω → ℝ) := by
    ext x
    by_cases h : x ∈ A i <;> by_cases k : x ∈ A j <;> simp [g, h, k]
  have hi₂ (i j) : Integrable (fun x => g i x * g j x) P := by
    rw [hij]
    exact (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))
  have hS : Integrable S P := integrable_finsetSum _ (fun i _ => hi i)
  have hsum : ∫ x, S x ∂P = d := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [he, d]
  have expan (x) : S x ^ 2 = ∑ i, ∑ j, g i x * g j x := by
    simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hs₂ : Integrable (fun x => S x ^ 2) P := by
    simp only [expan]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi₂ i j
  have hsecond : ∫ x, S x ^ 2 ∂P ≤ d + d ^ 2 := by
    simp only [expan]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi₂ i j))]
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((if i = j then p else 0) + p * p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hi₂ i j)]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hij, integral_indicator_one ((hA i).inter (hA j))]
        split_ifs with h
        · rw [h, inter_self, hval]
          exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add]
          exact hpair i j h
      _ = _ := by simp [Finset.sum_add_distrib, d]; ring
  have hf' : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  have hg (i) : (fun x => g i x * f x) = (A i).indicator f := by
    ext x
    by_cases h : x ∈ A i <;> simp [g, h]
  have hig (i) : Integrable (fun x => g i x * f x) P := by
    rw [hg]
    exact hf'.indicator (hA i)
  have hsf : Integrable (fun x => S x * f x) P := by
    simp only [S, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => hig i
  let t := Real.sqrt d
  have ht : 0 < t := Real.sqrt_pos.2 hd
  have ht₂ : t ^ 2 = d := Real.sq_sqrt hd.le
  have bound : (∫ x, 2 * t * (S x * f x - d * f x) ∂P) ≤
      ∫ x, S x ^ 2 - 2 * d * S x + (d ^ 2 + d) ∂P := by
    apply integral_mono ((hsf.sub (hf'.const_mul d)).const_mul _)
      ((hs₂.sub (hS.const_mul _)).add (integrable_const _))
    intro x
    have hx : f x ^ 2 ≤ 1 := pow_le_one₀ (hb x).1 (hb x).2
    change 2 * t * (S x * f x - d * f x) ≤ S x ^ 2 - 2 * d * S x + (d ^ 2 + d)
    nlinarith [sq_nonneg (S x - d - t * f x), mul_le_mul_of_nonneg_left hx (sq_nonneg t)]
  have hsub : Integrable (fun x => S x ^ 2 - 2 * d * S x) P :=
    hs₂.sub (hS.const_mul _)
  rw [integral_const_mul, integral_sub hsf (hf'.const_mul d), integral_const_mul,
    integral_add hsub (integrable_const _),
    integral_sub hs₂ (hS.const_mul _), integral_const_mul, hsum, integral_const] at bound
  simp only [probReal_univ, one_smul] at bound
  have hsf' : (∫ x, S x * f x ∂P) ≤ d * ((∫ x, f x ∂P) + t⁻¹) := by
    have heq : d * t⁻¹ = t := by rw [← ht₂, sq, mul_inv_cancel_right₀ ht.ne']
    rw [mul_add, heq]
    apply le_of_mul_le_mul_left _ ht
    nlinarith
  by_contra! h
  apply (not_lt.mpr hsf')
  simp only [S, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hig i)]
  calc
    _ = ∑ _i : Fin m, p * ((∫ x, f x ∂P) + t⁻¹) := by simp [d, mul_assoc]
    _ < _ := by
      apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      intro i _
      have hh := h i
      unfold ProbabilityTheory.cond at hh
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, hval,
        smul_eq_mul, lt_inv_mul_iff₀ hp] at hh
      rw [hg, integral_indicator (hA i)]
      exact hh

private theorem lower_finite {α : ℝ}
    {ψ : (n : ℕ) → (Fin n → Point) → ℝ} (hψ : levelTest α ψ)
    {n m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) (hsize : 2 ^ m * r ≤ 1 / 4) :
    ∃ μ : Measure Point, (regularLaw μ ∧ alternativeLaw μ) ∧
      r / 9 ≤ signalStrength μ {t | 0 < signalMass μ t} ∧
      1 - α - (Real.sqrt (m * (1 - r) ^ n))⁻¹ ≤ ∫ x, 1 - ψ n x ∂samples n μ := by
  have h1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)
  have hr' : r < 1 := by nlinarith
  let a (i : Fin m) := (2 : ℝ) ^ i.val * (2 * r)
  let b (i : Fin m) := r / a i
  have ha (i) : 0 < a i := by unfold a; positivity
  have ha' (i) : 2 * a i ≤ 1 := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) i.isLt.le) hr.le]
  have hb (i) : 0 < b i := div_pos hr (ha i)
  have hb' (i) : 2 * b i ≤ 1 := by
    rw [show b i = r / a i from rfl, ← mul_div_assoc, div_le_iff₀ (ha i), one_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  let H (i) := hole (a i) (b i)
  have hmH (i) : MeasurableSet (H i) := hole_ms _ _
  have hval (i) : base.real (H i) = r := by
    unfold H
    rw [hole_area (ha i) (ha' i) (hb i) (hb' i)]
    exact mul_div_cancel₀ _ (ha i).ne'
  have hd (i j : Fin m) (hij : i < j) : Disjoint (H i) (H j) := by
    have h : 2 * a i ≤ a j := by
      unfold a
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)
    rw [disjoint_left]
    intro z hz hw
    exact (not_lt.mpr (le_trans hw.1.2 (neg_le_neg h))) hz.1.1
  have hpair (i j) (hij : i ≠ j) :
      (samples n base).real (avoid n (H i) ∩ avoid n (H j)) ≤
        (1 - r) ^ n * (1 - r) ^ n := by
    have dis : Disjoint (H i) (H j) :=
      (lt_or_gt_of_ne hij).elim (hd i j) (fun h => (hd j i h).symm)
    have he : avoid n (H i) ∩ avoid n (H j) = avoid n (H i ∪ H j) := by
      rw [avoid, avoid, avoid, compl_union, pi_inter_distrib]
    have hu := measureReal_mono (μ := base) (subset_univ (H i ∪ H j))
    rw [measureReal_union dis (hmH j), hval, hval, probReal_univ] at hu
    rw [he, avoid_prob n _ ((hmH i).union (hmH j)), measureReal_union dis (hmH j),
      hval, hval, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  obtain ⟨i, hi⟩ := many_events (samples n base) (fun i => avoid n (H i))
    (fun i => MeasurableSet.univ_pi fun _ => (hmH i).compl)
    (pow_pos (sub_pos.mpr hr') n) hm (fun i => by rw [avoid_prob n _ (hmH i), hval])
    hpair (ψ n) (hψ.1 n) (hψ.2.1 n)
  obtain ⟨hreg, halt, hs⟩ := single_alt (ha i) (ha' i) (hb i) (hb' i)
  rw [← hole_area (ha i) (ha' i) (hb i) (hb' i), hval i] at hs
  let μ := cond base (H i)ᶜ
  have : IsProbabilityMeasure μ := hreg.1
  refine ⟨μ, ⟨hreg, halt⟩, hs, ?_⟩
  have hiψ : Integrable (ψ n) (samples n μ) :=
    Integrable.of_bound (hψ.1 n).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hψ.2.1 n x).1]
      exact (hψ.2.1 n x).2)
  have hc : base (H i)ᶜ ≠ 0 := by
    intro h
    have he := measureReal_compl (μ := base) (hmH i)
    rw [hval, probReal_univ, Measure.real_def, h, ENNReal.toReal_zero] at he
    linarith
  rw [integral_sub (integrable_const _) hiψ, integral_const, probReal_univ, one_smul,
    iid_cond n _ (hmH i) hc]
  linarith [hψ.2.2 n base (regular_of_ac (Measure.AbsolutelyContinuous.refl _)) base_null]

private def countScales (n : ℕ) := ⌊Real.log n / 2⌋₊
private def removed (n : ℕ) := detectionRate n / 4

private theorem scales {n : ℕ} (hn : 4 ≤ Real.log n) (hn' : 0 < (n : ℝ)) :
    0 < countScales n ∧ 0 < removed n ∧ 2 ^ countScales n * removed n ≤ 1 / 4 ∧
      Real.exp (Real.log (Real.log n) / 2) / 4 ≤
        countScales n * (1 - removed n) ^ n := by
  let L := Real.log n
  let m := countScales n
  let r := removed n
  have hL : 4 ≤ L := hn
  have hL' : 0 < L := by linarith
  have hm₁ : L / 4 ≤ m := by
    have : L / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hm₂ : (m : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
  have hm : 0 < (m : ℝ) := by linarith
  have hlog := Real.log_pos (by linarith : 1 < L)
  have hr : 0 < r := by
    change 0 < Real.log L / n / 4
    positivity
  have he : Real.log L ≤ Real.exp (L / 2) := by
    have h := Real.log_le_sub_one_of_pos (half_pos hL')
    rw [Real.log_div hL'.ne' (by norm_num)] at h
    linarith [Real.add_one_le_exp (L / 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (2 : ℝ) ^ m ≤ Real.exp (L / 2) := by
    calc
      _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr hm₂
  have hs : 2 ^ m * r ≤ 1 / 4 := by
    change 2 ^ m * (Real.log L / n / 4) ≤ 1 / 4
    have hh := mul_le_mul hpow he hlog.le (Real.exp_pos _).le
    rw [← Real.exp_add, add_halves, Real.exp_log hn'] at hh
    field_simp
    linarith
  refine ⟨Nat.cast_pos.mp hm, hr, hs, ?_⟩
  have hr' : r ≤ 1 / 2 := by
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hp : Real.exp (-(2 * r)) ≤ 1 - r := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * r))
      (by linarith : 0 ≤ 1 - r)]
  have hp' := pow_le_pow_left₀ (Real.exp_pos _).le hp n
  have heq : (n : ℝ) * -(2 * r) = -(Real.log L / 2) := by
    change (n : ℝ) * -(2 * (Real.log L / n / 4)) = _
    field_simp
    ring
  rw [← Real.exp_nat_mul, heq] at hp'
  apply le_trans _ (mul_le_mul hm₁ hp' (Real.exp_pos _).le hm.le)
  have hprod : L * Real.exp (-(Real.log L / 2)) = Real.exp (Real.log L / 2) := by
    nth_rw 1 [← Real.exp_log hL']
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_mul_eq_mul_div, hprod]

/-- For every level test there are continuous-marginal alternatives of strength at least
one thirty-sixth of the detection rate, with asymptotic rejection probability at most the level. -/
private theorem detection_lower_bound (α : ℝ) {ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ}
    (hψ : levelTest α ψ) :
    ∃ μ : ℕ → Measure (ℝ × ℝ),
      (∀ n, regularLaw (μ n) ∧ alternativeLaw (μ n)) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          1 / 36 * detectionRate n ≤ signalStrength (μ n) {η | 0 < signalMass (μ n) η} ∧
          1 - α - ε n ≤ ∫ x, (1 - ψ n x) ∂(Measure.pi fun _ : Fin n => μ n) := by
  let d (n : ℕ) := (countScales n : ℝ) * (1 - removed n) ^ n
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log n ∧ 0 < (n : ℝ) :=
    (hlog.eventually (eventually_ge_atTop _)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _))
  have hd : Tendsto d atTop atTop := by
    have hhalf := (Real.tendsto_log_atTop.comp hlog).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    apply tendsto_atTop_mono' _ _ ((Real.tendsto_exp_atTop.comp hhalf).atTop_div_const
      (by norm_num : (0 : ℝ) < 4))
    filter_upwards [he] with n hn
    exact (scales hn.1 hn.2).2.2.2
  let ε (n : ℕ) := (Real.sqrt (d n))⁻¹
  have hex (n : ℕ) : ∃ μ : Measure Point, (regularLaw μ ∧ alternativeLaw μ) ∧
      (4 ≤ Real.log n ∧ 0 < (n : ℝ) →
        1 / 36 * detectionRate n ≤ signalStrength μ {η | 0 < signalMass μ η} ∧
        1 - α - ε n ≤ ∫ x, 1 - ψ n x ∂samples n μ) := by
    by_cases h : 4 ≤ Real.log n ∧ 0 < (n : ℝ)
    · obtain ⟨hm, hr, hs, _⟩ := scales h.1 h.2
      obtain ⟨μ, hμ, h₁, h₂⟩ := lower_finite (n := n) hψ hm hr hs
      refine ⟨μ, hμ, fun _ => ⟨?_, h₂⟩⟩
      unfold removed at h₁
      linarith
    · obtain ⟨μ, hμ, _⟩ := lower_finite (n := n) (m := 1) (r := 1 / 8) hψ
        (by decide) (by norm_num) (by norm_num)
      exact ⟨μ, hμ, fun hn => (h hn).elim⟩
  choose μ hμ hbound using hex
  exact ⟨μ, hμ, ε, fun n => by unfold ε; positivity,
    (Real.tendsto_sqrt_atTop.comp hd).inv_tendsto_atTop, he.mono hbound⟩

private def emp (l : List Point) := (l.map Measure.dirac).sum

private instance emp_finite (l : List Point) : IsFiniteMeasure (emp l) := by
  induction l with
  | nil => simp only [emp, List.map_nil, List.sum_nil]; infer_instance
  | cons p l ih =>
    change IsFiniteMeasure (Measure.dirac p + emp l)
    infer_instance

private theorem emp_cons (p : Point) (l : List Point) :
    emp (p :: l) = Measure.dirac p + emp l := by simp [emp]

private theorem emp_count (l : List Point) (s : Set Point) :
    (emp l).real s = (l.map (s.indicator (1 : Point → ℝ))).sum := by
  classical
  induction l with
  | nil => simp [emp]
  | cons p l ih =>
    rw [emp_cons, measureReal_add_apply, ih, List.map_cons, List.sum_cons]
    by_cases hp : p ∈ s <;> simp [Measure.real_def, Measure.dirac_apply, hp]

private def Good {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (e : ℝ)
    (f : Ω → Prop) : Prop := P.real {x | ¬f x} ≤ e

private theorem Good.imp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {e d : ℝ} {f g : Ω → Prop} (h : Good P e f) (hed : e ≤ d)
    (hfg : ∀ x, f x → g x) : Good P d g :=
  (measureReal_mono (show {x | ¬g x} ⊆ {x | ¬f x} from
    fun x hx => mt (hfg x) hx)).trans (le_trans h hed)

private theorem Good.both {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {e d : ℝ} {f g : Ω → Prop} (h : Good P e f) (k : Good P d g) :
    Good P (e + d) (fun x => f x ∧ g x) := by
  unfold Good at *
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h k))
  refine measureReal_mono ?_
  intro x hx
  simp only [mem_union, mem_ofPred_eq]
  exact not_and_or.mp hx

private theorem all_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {e : ℝ} {m : ℕ} {f : Fin m → Ω → Prop} (h : ∀ i, Good P e (f i)) :
    Good P (m * e) (fun x => ∀ i, f i x) := by
  unfold Good at *
  refine le_trans ?_ ((measureReal_iUnion_fintype_le (μ := P) (fun i => {x | ¬f i x})).trans ?_)
  · refine measureReal_mono ?_
    intro x hx
    exact mem_iUnion.mpr (not_forall.mp hx)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private abbrev obs {n : ℕ} (x : Fin n → Point) := emp (List.ofFn x)

private theorem count_bound {μ : Measure Point} [IsProbabilityMeasure μ]
    (n : ℕ) {s : Set Point} (hs : MeasurableSet s)
    {v u : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) (hsv : n * μ.real s ≤ v) :
    Good (samples n μ) (2 * Real.exp (-(16 * u))) fun x =>
      |(obs x).real s - n * μ.real s| ≤ 64 * Real.sqrt (v * u) := by
  let p := μ.real s
  let f (z : Point) := s.indicator (1 : Point → ℝ) z - p
  have hf : Measurable f := (measurable_const.indicator hs).sub measurable_const
  let X (i : Fin n) (x : Fin n → Point) := f (x i)
  have hX : iIndepFun X (samples n μ) :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) fun _ => hf.aemeasurable
  have hXm (i) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hp : 0 ≤ p := measureReal_nonneg
  have hp' : p ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hi : Integrable (s.indicator (1 : Point → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hmean (i) : ∫ x, X i x ∂samples n μ = 0 := by
    refine ((measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_comp
      hf.aestronglyMeasurable).trans ?_
    unfold f
    rw [integral_sub hi (integrable_const _), integral_indicator_one hs, integral_const,
      probReal_univ, one_smul, sub_self]
  have hb (i) : ∀ᵐ x ∂samples n μ, |X i x| ≤ 1 := by
    filter_upwards with x
    by_cases hx : x i ∈ s <;> simp [X, f, hx, abs_le] <;> constructor <;> linarith
  have hvar : ∑ i, ∫ x, (X i x) ^ 2 ∂samples n μ ≤ v := by
    have hsecond (i) : ∫ x, (X i x) ^ 2 ∂samples n μ ≤ p := by
      have he := (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_comp
        (hf.pow_const 2).aestronglyMeasurable
      apply le_trans (le_of_eq he)
      have heq : (fun z => f z ^ 2) = fun z =>
          (1 - 2 * p) * s.indicator (1 : Point → ℝ) z + p ^ 2 := by
        ext z
        by_cases hz : z ∈ s <;> simp [f, hz]; ring
      rw [heq, integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
        integral_indicator_one hs, integral_const, probReal_univ, one_smul]
      unfold p
      nlinarith
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsecond i)).trans
      (by simpa [p] using hsv)
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  let t := 64 * Real.sqrt (v * u)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 64 * v := by
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨hv'.le, by nlinarith⟩) (by norm_num)
  have h := bernstein_inequality zero_le_one ht.le hX hXm hmean hb hvar
  have he : 16 * u ≤ t ^ 2 / (2 * (v + 1 * t / 3)) := by
    rw [le_div_iff₀ (by positivity)]
    have ht₂ : t ^ 2 = 64 ^ 2 * (v * u) := by
      unfold t
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht' hu'.le]
  unfold Good
  rw [Measure.real_def]
  apply le_trans _ (ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-(16 * u)))).le
  apply ENNReal.toReal_mono (by finiteness)
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by norm_num))))
  intro x hx
  change t ≤ |∑ i, X i x|
  simp only [X, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [mem_ofPred_eq, obs, emp_count, List.map_ofFn, List.sum_ofFn, Function.comp_def] at hx
  exact (not_le.mp hx).le

private abbrev Up := {s : Set ℝ // IsUpperSet s ∧ MeasurableSet s}

private def full : Up := ⟨univ, isUpperSet_univ, MeasurableSet.univ⟩
private def noneUp : Up := ⟨∅, isUpperSet_empty, MeasurableSet.empty⟩
private def above (x : ℝ) : Up := ⟨Ioi x, IsUpperSet.Ioi _, measurableSet_Ioi⟩
private def fromAt (x : ℝ) : Up := ⟨Ici x, IsUpperSet.Ici _, measurableSet_Ici⟩
private def meet (A B : Up) : Up := ⟨A.val ∩ B.val, A.2.1.inter B.2.1, A.2.2.inter B.2.2⟩

private theorem split_point {μ : Measure Point} (hμ : regularLaw μ)
    {S : Set Point} (hS : MeasurableSet S) (hp : 0 < μ.real S)
    (f : Point → ℝ) (hf : Measurable f) (hc : Continuous (cdf (μ.map f)))
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ A : Up, μ.real (S ∩ f ⁻¹' A.val) = r * μ.real S := by
  have := hμ.1
  have hn : μ S ≠ 0 := by
    intro h
    simp [Measure.real_def, h] at hp
  let ν := cond μ S
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hn
  have hc' : Continuous (cdf (ν.map f)) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero]
    exact (Measure.AbsolutelyContinuous.map cond_absolutelyContinuous hf)
      ((MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
        _ _).mp hc.continuousAt)
  let x := cdfQuantile (ν.map f) (1 - r)
  have hx : cdf (ν.map f) x = 1 - r :=
    cdf_cdfQuantile_eq_of_continuous _ hc' ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  have he : (ν.map f).real (Ioi x) = r := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, hx]
    ring
  refine ⟨above x, ?_⟩
  rw [map_measureReal_apply hf measurableSet_Ioi, Measure.real_def, cond_apply hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def,
    inv_mul_eq_div, div_eq_iff hp.ne'] at he
  exact he

private theorem bracket {m : ℕ} (hm : 0 < m) (F : ℕ → Up) (A : Up)
    (h₀ : (F 0).val ⊆ A.val) (hm' : A.val ⊆ (F m).val) :
    ∃ i : Fin m, (F i).val ⊆ A.val ∧ A.val ⊆ (F (i.val + 1)).val := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (F m).val ⊆ A.val
    · exact ⟨⟨m, Nat.lt_succ_self _⟩, h, hm'⟩
    have hm₀ : 0 < m := Nat.pos_of_ne_zero fun he => h (he.symm ▸ h₀)
    obtain ⟨i, hi⟩ := ih hm₀ (((F m).2.1.total A.2.1).resolve_left h)
    exact ⟨i.castSucc, hi⟩

private theorem grid {μ : Measure Point} (hμ : regularLaw μ)
    {S : Set Point} (hS : MeasurableSet S) (hp : 0 < μ.real S)
    (f : Point → ℝ) (hf : Measurable f) (hc : Continuous (cdf (μ.map f))) :
    ∃ (L : Fin 16 → Up) (T : Fin 16 → Set Point),
      (∀ i, MeasurableSet (T i) ∧ μ.real (T i) = μ.real S / 16) ∧
      ∀ A : Up, ∃ i, (L i).val ⊆ A.val ∧
        T i ∩ f ⁻¹' A.val = (S ∩ f ⁻¹' A.val) \ (S ∩ f ⁻¹' (L i).val) := by
  have := hμ.1
  have hh (k : ℕ) : ∃ U : Up, (k = 0 → U = noneUp) ∧ (k = 16 → U = full) ∧
      (k ≤ 16 → μ.real (S ∩ f ⁻¹' U.val) = k / 16 * μ.real S) := by
    by_cases hk : k = 0
    · subst k
      exact ⟨noneUp, by simp [noneUp]⟩
    by_cases hk' : 16 ≤ k
    · refine ⟨full, fun h => (hk h).elim, fun _ => rfl, fun h => ?_⟩
      rw [le_antisymm h hk']
      simp [full]
    obtain ⟨U, hu⟩ := split_point hμ hS hp f hf hc (r := k / 16)
      ⟨by positivity, by rw [div_lt_one (by norm_num)]; exact_mod_cast lt_of_not_ge hk'⟩
    exact ⟨U, fun h => (hk h).elim, fun h => (hk' h.ge).elim, fun _ => hu⟩
  choose F h₀ h₁ hF using hh
  let D (k : ℕ) := S ∩ f ⁻¹' (F k).val
  have ms k : MeasurableSet (D k) := hS.inter (hf (F k).2.2)
  refine ⟨fun i => F i, fun i => D (i.val + 1) \ D i, ?_, ?_⟩
  · intro i
    have hi : i.val + 1 ≤ 16 := i.isLt
    have hlt : μ.real (D i) < μ.real (D (i.val + 1)) := by
      unfold D
      rw [hF i i.isLt.le, hF _ hi]
      push_cast
      linarith
    have sub : (F i).val ⊆ (F (i.val + 1)).val :=
      ((F i).2.1.total (F (i.val + 1)).2.1).resolve_right fun h =>
        hlt.not_ge (measureReal_mono (inter_subset_inter_right S (preimage_mono h)))
    refine ⟨(ms _).diff (ms _), ?_⟩
    rw [measureReal_sdiff (show D i ⊆ D (i.val + 1) from
      inter_subset_inter_right S (preimage_mono sub)) (ms _)]
    unfold D
    rw [hF i i.isLt.le, hF _ hi]
    push_cast
    ring
  · intro A
    obtain ⟨i, hi, hi'⟩ := bracket (m := 16) (by decide) F A
      (by rw [h₀ _ rfl]; exact empty_subset _) (by rw [h₁ _ rfl]; exact subset_univ _)
    refine ⟨i, hi, ?_⟩
    ext x
    simp only [D, mem_inter_iff, Set.mem_sdiff, mem_preimage]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1, hi' h.1.2⟩, h.2⟩, h.1.2⟩⟩

private def rect (A B : Up) := A.val ×ˢ B.val

private theorem rect_ms (A B : Up) : MeasurableSet (rect A B) := A.2.2.prod B.2.2

private def err {n : ℕ} (μ : Measure Point) (x : Fin n → Point) (s : Set Point) :=
  (obs x).real s - n * μ.real s

private def Uniform {n : ℕ} (μ : Measure Point) (S : Set Point) (D : ℝ)
    (x : Fin n → Point) : Prop :=
  ∀ A B, |err μ x (S ∩ rect A B)| ≤ D

private theorem err_split {μ : Measure Point} [IsProbabilityMeasure μ]
    {n : ℕ} (x : Fin n → Point) {s t : Set Point} (ht : MeasurableSet t) (h : t ⊆ s) :
    err μ x s = err μ x (s \ t) + err μ x t := by
  unfold err
  rw [measureReal_sdiff h ht, measureReal_sdiff h ht]
  ring

private theorem failure_step {u : ℝ} :
    16 * (16 * (2 * Real.exp (-(16 * u)))) +
        (16 * (1024 * Real.exp (-(16 * (u + 1)))) +
         16 * (1024 * Real.exp (-(16 * (u + 1))))) ≤ 1024 * Real.exp (-(16 * u)) := by
  have he : 128 ≤ Real.exp 16 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 + 1) h 8
    rw [← Real.exp_nat_mul] at h'
    norm_num at h'
    linarith
  rw [show -(16 * (u + 1)) = -(16 * u) - 16 by ring, Real.exp_sub]
  have h := div_le_div_of_nonneg_left (Real.exp_pos (-(16 * u))).le (by norm_num) he
  linarith [Real.exp_pos (-(16 * u))]

private theorem uniform_step {μ : Measure Point} [IsProbabilityMeasure μ]
    {S : Set Point} (hS : MeasurableSet S) {n : ℕ} {x : Fin n → Point}
    {L R : Fin 16 → Up} {T U : Fin 16 → Set Point} {d D : ℝ}
    (hL : ∀ A : Up, ∃ i, (L i).val ⊆ A.val ∧
      T i ∩ Prod.fst ⁻¹' A.val = (S ∩ Prod.fst ⁻¹' A.val) \ (S ∩ Prod.fst ⁻¹' (L i).val))
    (hR : ∀ B : Up, ∃ j, (R j).val ⊆ B.val ∧
      U j ∩ Prod.snd ⁻¹' B.val = (S ∩ Prod.snd ⁻¹' B.val) \ (S ∩ Prod.snd ⁻¹' (R j).val))
    (hg : ∀ i j, |err μ x (S ∩ rect (L i) (R j))| ≤ d)
    (hl : ∀ i, Uniform μ (T i) D x) (hr : ∀ j, Uniform μ (U j) D x) :
    Uniform μ S (D + (D + d)) x := by
  intro A B
  obtain ⟨i, hi, hi'⟩ := hL A
  obtain ⟨j, hj, hj'⟩ := hR B
  have e₁ : (S ∩ rect A B) \ (S ∩ rect (L i) B) = T i ∩ rect A B := by
    ext z
    have h := Set.ext_iff.mp hi' z
    simp only [rect, mem_inter_iff, mem_prod, Set.mem_sdiff, mem_preimage] at h ⊢
    tauto
  have e₂ : (S ∩ rect (L i) B) \ (S ∩ rect (L i) (R j)) = U j ∩ rect (L i) B := by
    ext z
    have h := Set.ext_iff.mp hj' z
    simp only [rect, mem_inter_iff, mem_prod, Set.mem_sdiff, mem_preimage] at h ⊢
    tauto
  rw [err_split x (hS.inter (rect_ms (L i) B))
    (show S ∩ rect (L i) B ⊆ S ∩ rect A B from fun _ h => ⟨h.1, hi h.2.1, h.2.2⟩),
    e₁, err_split x (hS.inter (rect_ms (L i) (R j)))
    (show S ∩ rect (L i) (R j) ⊆ S ∩ rect (L i) B from fun _ h => ⟨h.1, h.2.1, hj h.2.2⟩),
    e₂]
  exact (abs_add_le _ _).trans (add_le_add (hl i A B)
    ((abs_add_le _ _).trans (add_le_add (hr j (L i) B) (hg i j))))

private theorem uniform_bound {μ : Measure Point} (hμ : regularLaw μ)
    (n : ℕ) {S : Set Point} (hS : MeasurableSet S) {u v : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ v) (hm : n * μ.real S ≤ v) :
    Good (samples n μ) (1024 * Real.exp (-(16 * u)))
      (Uniform μ S (512 * Real.sqrt (v * u))) := by
  have := hμ.1
  obtain ⟨k, hk⟩ := exists_nat_ge v
  induction k generalizing S u v with
  | zero => norm_num at hk; linarith
  | succ k ih =>
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    by_cases small : n * μ.real S ≤ 32 * u
    · refine (count_bound n hS hu hv hm).imp
        (by linarith [Real.exp_pos (-(16 * u))]) ?_
      intro x hx A B
      have hr : u ≤ Real.sqrt (v * u) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      have h₁ : (obs x).real (S ∩ rect A B) ≤ (obs x).real S :=
        measureReal_mono inter_subset_left
      have h₂ := mul_le_mul_of_nonneg_left
        (measureReal_mono (μ := μ) (show S ∩ rect A B ⊆ S from inter_subset_left))
          (Nat.cast_nonneg (α := ℝ) n)
      unfold err
      rw [abs_le] at hx ⊢
      constructor
      · linarith [show 0 ≤ (obs x).real (S ∩ rect A B) from measureReal_nonneg]
      · linarith [show 0 ≤ n * μ.real (S ∩ rect A B) by positivity]
    have hp : 0 < μ.real S := pos_of_mul_pos_right (by linarith : 0 < n * μ.real S)
      (Nat.cast_nonneg _)
    obtain ⟨L, T, ht, hL⟩ := grid hμ hS hp _ measurable_fst hμ.2.1
    obtain ⟨R, U, hw, hR⟩ := grid hμ hS hp _ measurable_snd hμ.2.2
    have hrec (V : Fin 16 → Set Point) (h : ∀ i, MeasurableSet (V i) ∧
        μ.real (V i) = μ.real S / 16) :
        Good (samples n μ) (16 * (1024 * Real.exp (-(16 * (u + 1))))) fun x =>
          ∀ i, Uniform μ (V i) (512 * Real.sqrt (v / 16 * (u + 1))) x := by
      have hh := all_good (m := 16) fun i => ih (h i).1
        (show 1 ≤ u + 1 by linarith) (show u + 1 ≤ v / 16 by linarith)
        (by rw [(h i).2, ← mul_div_assoc]; linarith) (by push_cast at hk; linarith)
      norm_num at hh
      exact hh
    have hg := all_good (m := 16) fun i => all_good (m := 16) fun j =>
      count_bound (μ := μ) n (hS.inter (rect_ms (L i) (R j))) hu hv
        ((mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left)
          (Nat.cast_nonneg _)).trans hm)
    refine (hg.both ((hrec T ht).both (hrec U hw))).imp
      (by push_cast; exact failure_step) ?_
    rintro x ⟨hx, hl, hr⟩ A B
    have hb := uniform_step (x := x) (μ := μ) (d := 64 * Real.sqrt (v * u))
      hS hL hR hx hl hr A B
    apply hb.trans
    have hs : Real.sqrt (v / 16 * (u + 1)) ≤ 3 / 8 * Real.sqrt (v * u) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    linarith [Real.sqrt_nonneg (v * u)]

private def row (A : Up) (y : ℝ) (q : Point) :=
  (rect A full).indicator (1 : Point → ℝ) q -
    (rect A (above y)).indicator (1 : Point → ℝ) q -
    (rect A (fromAt y)).indicator (1 : Point → ℝ) q

open scoped Classical in
private theorem row_val (A : Up) (y : ℝ) (q : Point) :
    row A y q = if q.1 ∈ A.val then Real.sign (y - q.2) else 0 := by
  classical
  by_cases h : q.1 ∈ A.val
  · rcases lt_trichotomy q.2 y with h' | h' | h'
    · simp [row, rect, full, above, fromAt, h, h'.not_ge, h'.not_gt, Real.sign_of_pos
        (sub_pos.mpr h')]
    · simp [row, rect, full, above, fromAt, h, h']
    · simp [row, rect, full, above, fromAt, h, h', h'.le, Real.sign_of_neg (sub_neg.mpr h')]
  · simp [row, rect, h]

private theorem row_score (p : Point) :
    (fun q => score (p, q)) =
      fun q => row full p.2 q - row (above p.1) p.2 q - row (fromAt p.1) p.2 q := by
  funext q
  simp only [row_val, score, full, above, fromAt, mem_univ, mem_Ioi, mem_Ici, ite_true]
  rcases lt_trichotomy q.1 p.1 with h | h | h
  · simp [h.not_ge, h.not_gt, Real.sign_of_pos (sub_pos.mpr h)]
  · simp [h]
  · simp [h, h.le, Real.sign_of_neg (sub_neg.mpr h)]

private theorem cell_int (ν : Measure Point) [IsFiniteMeasure ν] (A B : Up) :
    Integrable ((rect A B).indicator (1 : Point → ℝ)) ν :=
  (integrable_const _).indicator (rect_ms A B)

private theorem row_int (ν : Measure Point) [IsFiniteMeasure ν] (A : Up) (y : ℝ) :
    Integrable (row A y) ν :=
  ((cell_int ν A full).sub (cell_int ν A (above y))).sub (cell_int ν A (fromAt y))

private theorem row_integral (ν : Measure Point) [IsFiniteMeasure ν] (A : Up) (y : ℝ) :
    ∫ q, row A y q ∂ν = ν.real (rect A full) -
      ν.real (rect A (above y)) - ν.real (rect A (fromAt y)) := by
  unfold row
  rw [integral_sub ((cell_int ν A full).sub' (cell_int ν A (above y))) (cell_int _ _ _),
    integral_sub (cell_int _ _ _) (cell_int _ _ _)]
  simp only [integral_indicator_one (rect_ms _ _)]

private theorem score_integral (ν : Measure Point) [IsFiniteMeasure ν] (p : Point) :
    ∫ q, score (p, q) ∂ν = (∫ q, row full p.2 q ∂ν) -
      (∫ q, row (above p.1) p.2 q ∂ν) - ∫ q, row (fromAt p.1) p.2 q ∂ν := by
  rw [row_score,
    integral_sub ((row_int ν full p.2).sub' (row_int ν (above p.1) p.2)) (row_int _ _ _),
    integral_sub (row_int _ _ _) (row_int _ _ _)]

private theorem cross_err {ν ρ : Measure Point} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {w D : ℝ} (h : ∀ A B, |ν.real (rect A B) - w * ρ.real (rect A B)| ≤ D)
    (ζ : Measure Point) [IsFiniteMeasure ζ] :
    |cross ζ ν - w * cross ζ ρ| ≤ 9 * D * ζ.real univ := by
  have hr (A : Up) (y : ℝ) :
      |(∫ q, row A y q ∂ν) - w * ∫ q, row A y q ∂ρ| ≤ 3 * D := by
    rw [row_integral, row_integral]
    have h₁ := abs_le.mp (h A full)
    have h₂ := abs_le.mp (h A (above y))
    have h₃ := abs_le.mp (h A (fromAt y))
    rw [abs_le]
    constructor <;> linarith
  rw [cross, cross, integral_prod _ (score_int _), integral_prod _ (score_int _),
    ← integral_const_mul, ← integral_sub (score_int _).integral_prod_left
      ((score_int _).integral_prod_left.const_mul _), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with p
  rw [Real.norm_eq_abs, score_integral, score_integral]
  have h₁ := abs_le.mp (hr full p.2)
  have h₂ := abs_le.mp (hr (above p.1) p.2)
  have h₃ := abs_le.mp (hr (fromAt p.1) p.2)
  rw [abs_le]
  constructor <;> linarith

private def pairs (ν : Measure Point) (S : Set Point) :=
  cross (ν.restrict S) (ν.restrict S)

private theorem pairs_abs (ν : Measure Point) [IsFiniteMeasure ν] (S : Set Point) :
    |pairs ν S| ≤ ν.real S ^ 2 := by
  unfold pairs cross
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (Eventually.of_forall score_bound)).trans
  rw [← univ_prod_univ, measureReal_prod_prod]
  simp [Measure.real_def, sq]

private theorem Uniform.bounds {μ : Measure Point} [IsProbabilityMeasure μ]
    {S : Set Point} {D : ℝ} {n : ℕ} {x : Fin n → Point} (h : Uniform μ S D x) :
    |(obs x).real S - n * μ.real S| ≤ D ∧
    |pairs (obs x) S - (n : ℝ) ^ 2 * pairs μ S| ≤
      9 * D * ((obs x).real S + n * μ.real S) := by
  have hh (A B : Up) : |((obs x).restrict S).real (rect A B) -
      n * (μ.restrict S).real (rect A B)| ≤ D := by
    rw [measureReal_restrict_apply (rect_ms A B), measureReal_restrict_apply (rect_ms A B),
      inter_comm]
    exact h A B
  refine ⟨by simpa [err, rect, full] using h full full, ?_⟩
  have h₁ := cross_err hh ((obs x).restrict S)
  have h₂ := cross_err hh (μ.restrict S)
  rw [cross_comm (μ.restrict S) ((obs x).restrict S)] at h₂
  simp only [Measure.real_def, Measure.restrict_apply_univ] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  unfold pairs Measure.real
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₂.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg n)]

open maximalThresholdedKendall
open WantedExt.Biology.MaximalThresholdedKendallTauWanted

private theorem cross_point (p : Point) (l : List Point) :
    cross (Measure.dirac p) (emp l) = (l.map fun q => score (p, q)).sum := by
  induction l with
  | nil => simp [emp, cross]
  | cons q l ih =>
    rw [emp_cons, cross_comm, cross_add, cross_comm (emp l), ih, List.map_cons,
      List.sum_cons, cross_comm (Measure.dirac q)]
    congr 1
    rw [cross, integral_prod _ (score_int _), integral_dirac, integral_dirac]

private theorem empirical_pairs (l : List Point) :
    cross (emp l) (emp l) = (l.offDiag.map score).sum := by
  induction l with
  | nil => simp [emp, cross, List.offDiag]
  | cons p l ih =>
    have he : cross (Measure.dirac p) (Measure.dirac p) = 0 := by
      rw [cross, integral_prod _ (score_int _), integral_dirac, integral_dirac]
      simp [score]
    have hs : (fun q => score (q, p)) = (fun q => score (p, q)) := by
      funext q
      unfold score
      dsimp only
      rw [← neg_sub p.1 q.1, ← neg_sub p.2 q.2, Real.sign_neg, Real.sign_neg, neg_mul_neg]
    rw [emp_cons, cross_sum, ih, he, cross_point, ((List.offDiag_cons_perm p l).map score).sum_eq]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hs]
    ring

private def orientPair (z : Point × Point) :=
  orientation z.1.1 z.2.1 * orientation z.1.2 z.2.2

private theorem total_eq (l : List Point) :
    ((l.offDiag.map orientPair).sum : ℝ) = cross (emp l) (emp l) := by
  have ho (x y : ℝ) : (orientation x y : ℝ) = Real.sign (x - y) := by
    rcases lt_trichotomy x y with h | h | h
    · simp [orientation, h, Real.sign_of_neg (sub_neg.mpr h)]
    · simp [orientation, h]
    · simp [orientation, h, h.not_gt, Real.sign_of_pos (sub_pos.mpr h)]
  rw [empirical_pairs]
  refine (List.sum_map_hom l.offDiag orientPair (Int.castRingHom ℝ)).symm.trans ?_
  simp [orientPair, Function.comp_def, ho]
  rfl

private def quadrant (t : Point) := rect (fromAt t.1) (fromAt t.2)

private theorem restrict_emp (l : List Point) (t : Point) :
    (emp l).restrict (quadrant t) =
      emp (l.filter fun p => decide (t.1 ≤ p.1 ∧ t.2 ≤ p.2)) := by
  induction l with
  | nil => simp [emp]
  | cons p l ih =>
    rw [emp_cons, Measure.restrict_add, ih, List.filter_cons]
    by_cases hp : t.1 ≤ p.1 ∧ t.2 ≤ p.2
    · simp only [hp]
      congr 1
      ext s hs
      rw [Measure.restrict_apply hs, Measure.dirac_apply, Measure.dirac_apply]
      have hm : p ∈ quadrant t := hp
      by_cases h : p ∈ s <;> simp [h, hm]
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
      have he : (Measure.dirac p).restrict (quadrant t) = 0 := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.dirac_apply]
        have hm : p ∉ quadrant t := hp
        simp [hm]
      rw [he, zero_add]

private theorem emp_length (l : List Point) : (emp l).real univ = l.length := by
  induction l with
  | nil => simp [emp]
  | cons p l ih =>
    rw [emp_cons, measureReal_add_apply, ih, probReal_univ, List.length_cons]
    push_cast
    ring

private def factor (m : ℝ) :=
  Real.sqrt (9 * m * (m - 1) / (2 * (2 * m + 5))) / (m * (m - 1))

private theorem at_eq (l : List Point) (t : Point) :
    atCutoff l t = if (emp l).real (quadrant t) < 2 then ⊥ else
      ↑(pairs (emp l) (quadrant t) * factor ((emp l).real (quadrant t))) := by
  let k := l.filter fun p => decide (t.1 ≤ p.1 ∧ t.2 ≤ p.2)
  have h : (emp l).real (quadrant t) = k.length := by
    rw [← emp_length k, ← restrict_emp]
    simp [Measure.real_def]
  rw [h, pairs, restrict_emp, ← total_eq]
  unfold atCutoff factor
  dsimp only
  simp only [show ((k.length : ℝ) < 2) ↔ (k.length < 2) by norm_cast, k]
  split
  · rfl
  · congr 1
    exact div_mul_eq_mul_div _ _ _ |>.trans (mul_div_assoc _ _ _)

private theorem median_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (t : ℝ)
    (h : (n : ℝ) / 2 < ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (a i)) :
    orderStatistic a (n / 2) ≤ t := by
  let f := (Iic t).indicator (1 : ℝ → ℝ)
  let u := (Finset.univ : Finset (Fin n)).val.map a
  let l := u.sort (· ≤ ·)
  have hl : l.length = n := by simp [l, u]
  have he : (l.map f).sum = ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (a i) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    unfold l
    rw [Multiset.sort_eq]
    unfold u
    rw [Multiset.map_map]
    rfl
  let k := n / 2 - 1
  have hk : k < l.length := by unfold k; omega
  change l.getD k 0 ≤ t
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  by_contra! ht
  have hzero : ((l.drop k).map f).sum = 0 := by
    have hf : (l.drop k).map f = (l.drop k).map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      have hh : l[k] ≤ l[k+i] := by
        by_cases hi' : i = 0
        · subst i
          exact le_rfl
        exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort u (· ≤ ·))
          k (k + i) hk (by change k + i < l.length; omega) (by omega)
      exact indicator_of_notMem (not_le.mpr (ht.trans_le hh)) _
    rw [hf, List.sum_map_zero]
  have bound (w : List ℝ) : (w.map f).sum ≤ (w.length : ℝ) := by
    induction w with
    | nil => simp
    | cons z w ih =>
      have hb : f z ≤ 1 := by by_cases hx : z ∈ Iic t <;> simp [f, hx]
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith
  rw [← he, ← List.take_append_drop k l, List.map_append, List.sum_append, hzero, add_zero] at h
  have hb := bound (l.take k)
  rw [List.length_take, min_eq_left hk.le] at hb
  have : (k : ℝ) * 2 ≤ n := by exact_mod_cast (show k * 2 ≤ n by unfold k; omega)
  linarith

private theorem median_good {μ : Measure Point} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (f : Point → ℝ) (hf : Measurable f) {δ t u : ℝ}
    (ht : 1 / 2 + δ ≤ cdf (μ.map f) t) (hu : 1 ≤ u) (hn' : u ≤ n)
    (hδ : 64 * Real.sqrt ((n : ℝ) * u) < n * δ) :
    Good (samples n μ) (2 * Real.exp (-(16 * u))) fun x =>
      orderStatistic (fun i => f (x i)) (n / 2) ≤ t := by
  let S := f ⁻¹' Iic t
  have hs : μ.real S ≤ 1 := measureReal_le_one
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic] at ht
  refine (count_bound (μ := μ) n (hf measurableSet_Iic) hu hn'
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hs)).imp le_rfl ?_
  intro x hx
  apply median_le hn
  have he : (n : ℝ) / 2 < (obs x).real S := by
    have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)
    unfold S
    linarith [(abs_le.mp hx).1]
  rw [obs, emp_count, List.map_ofFn, List.sum_ofFn] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f (x i) ∈ Iic t <;> simp [S, hi]

private theorem factor_est {m : ℝ} (hm : 2 ≤ m) :
    0 < factor m ∧ 1 / 2 ≤ factor m * (m * Real.sqrt m) ∧
    factor m * (m * Real.sqrt m) ≤ 4 := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m - 1 := by linarith
  have hf : 0 < factor m := by unfold factor; positivity
  have he : (factor m * (m * Real.sqrt m)) ^ 2 =
      9 * m ^ 2 / (2 * (2 * m + 5) * (m - 1)) := by
    unfold factor
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow m (Real.sqrt m),
      Real.sq_sqrt hm₀.le]
    field_simp
  have hl : 1 / 4 ≤ (factor m * (m * Real.sqrt m)) ^ 2 := by
    rw [he, le_div_iff₀ (by positivity)]
    nlinarith
  have hu : (factor m * (m * Real.sqrt m)) ^ 2 ≤ 16 := by
    rw [he, div_le_iff₀ (by positivity)]
    nlinarith
  have hp : 0 < factor m * (m * Real.sqrt m) := by positivity
  exact ⟨hf, by nlinarith, by nlinarith⟩

private theorem upper_algebra {m E P v u : ℝ} (hu : 1 ≤ u) (hm : 2 ≤ m)
    (hE : 0 ≤ E) (hv : v ≤ 9 * E + u) (hv' : u ≤ v)
    (hcount : |m - E| ≤ 512 * Real.sqrt (v * u))
    (hP : |P| ≤ 9 * (512 * Real.sqrt (v * u)) * (m + E))
    (habs : |P| ≤ m ^ 2) :
    P * factor m ≤ 10000000 * Real.sqrt u := by
  obtain ⟨hf, _, hf'⟩ := factor_est hm
  have hm' : 0 < m := by linarith
  have hu' : 0 < u := by linarith
  have hv₀ : 0 < v := by linarith
  have hsq := Real.sq_sqrt hu'.le
  have hsm := Real.sq_sqrt hm'.le
  by_cases h : m ≤ 1000000000000 * u
  · have hr : Real.sqrt m ≤ 1000000 * Real.sqrt u := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow, hsq]
      exact ⟨by positivity, by linarith⟩
    have hp := mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs) hf.le
    have he := mul_le_mul_of_nonneg_right hf' (Real.sqrt_nonneg m)
    calc
      _ ≤ m ^ 2 * factor m := hp
      _ = factor m * (m * Real.sqrt m) * Real.sqrt m := by
        rw [mul_assoc, mul_assoc, ← sq, hsm]
        ring
      _ ≤ _ := by linarith [Real.sqrt_nonneg u]
  have hv₂ : v ≤ 25 * m := by
    by_contra! hb
    have hr : 512 * Real.sqrt (v * u) ≤ v / 100 := by
      rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 512), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left (show 3000000000 * u ≤ v by linarith) hv₀.le]
    linarith [(abs_le.mp hcount).1]
  have hd : 512 * Real.sqrt (v * u) ≤ 2560 * (Real.sqrt m * Real.sqrt u) := by
    rw [← Real.sqrt_mul hm'.le]
    have hr : Real.sqrt (v * u) ≤ 5 * Real.sqrt (m * u) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    linarith
  have hE' : E ≤ 2 * m := by
    have hr : 512 * Real.sqrt (v * u) ≤ m := by
      rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 512), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hv₂ hu'.le,
        mul_le_mul_of_nonneg_right (le_of_not_ge h) hm'.le]
    linarith [(abs_le.mp hcount).1]
  have hp : P ≤ 70000 * (m * Real.sqrt m) * Real.sqrt u := by
    have ha := mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 9))
      (show m + E ≤ 3 * m by linarith) (by positivity) (by positivity)
    linarith [(le_abs_self P).trans (hP.trans ha),
      show 0 ≤ m * Real.sqrt m * Real.sqrt u by positivity]
  linarith only [mul_le_mul_of_nonneg_right hp hf.le,
    mul_le_mul_of_nonneg_right hf' (Real.sqrt_nonneg u), Real.sqrt_nonneg u]

private theorem lower_algebra {m E P τ u : ℝ} (hu : 1 ≤ u) (hE : 0 < E)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hs : 10 ^ 24 * u < E * τ ^ 2)
    (hcount : |m - E| ≤ 512 * Real.sqrt (E * u))
    (hP : |P - E ^ 2 * τ| ≤ 9 * (512 * Real.sqrt (E * u)) * (m + E)) :
    2 ≤ m ∧ 10000000 * Real.sqrt u < P * factor m := by
  have hu' : 0 < u := by linarith
  have hs' : 10 ^ 12 * Real.sqrt u < Real.sqrt E * τ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hu'.le, Real.sq_sqrt hE.le]
    linarith
  have ha : 10 ^ 12 * Real.sqrt (E * u) < E * τ := by
    rw [Real.sqrt_mul hE.le]
    have he := mul_lt_mul_of_pos_left hs' (Real.sqrt_pos.2 hE)
    linarith only [he, congrArg (fun z => z * τ) (Real.sq_sqrt hE.le)]
  have hb : 1 ≤ Real.sqrt (E * u) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left (show τ ^ 2 ≤ 1 by nlinarith) hE.le]
  have he := mul_le_of_le_one_right hE.le hτ'
  have hm : 2 ≤ m := by linarith [(abs_le.mp hcount).1]
  have hm' : m ≤ 2 * E := by linarith [(abs_le.mp hcount).2]
  have hp : 10 ^ 11 * (E * Real.sqrt (E * u)) < P := by
    have hb' := mul_le_mul_of_nonneg_left (show m + E ≤ 3 * E by linarith)
      (show 0 ≤ 9 * (512 * Real.sqrt (E * u)) by positivity)
    linarith only [(abs_le.mp hP).1, hb', mul_lt_mul_of_pos_left ha hE,
      show 0 ≤ E * Real.sqrt (E * u) by positivity]
  obtain ⟨hf, hf', _⟩ := factor_est hm
  have hm₀ : 0 < m := by linarith
  have hsm : Real.sqrt m ≤ 2 * Real.sqrt E := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hE.le]
    linarith
  have h₁ := mul_le_mul hm' hsm (Real.sqrt_nonneg m) (by positivity)
  have h₂ : 20000000 * (m * Real.sqrt m) * Real.sqrt u < P := by
    rw [Real.sqrt_mul hE.le] at hp
    linarith only [hp, mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg u),
      show 0 ≤ E * Real.sqrt E * Real.sqrt u by positivity]
  exact ⟨hm, by linarith only [mul_lt_mul_of_pos_right h₂ hf,
    mul_le_mul_of_nonneg_right hf' (Real.sqrt_nonneg u)]⟩

private theorem cover (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hc : Continuous (cdf ν)) {n k : ℕ} (hn : 0 < (n : ℝ)) (hk : Real.log n ≤ k) :
    ∃ F : Fin (k + 1) → Up, ∀ A : Up, ∃ i, A.val ⊆ (F i).val ∧
      (ν.real (F i).val ≤ 3 * ν.real A.val ∨ n * ν.real (F i).val ≤ 1) := by
  have hex (j : ℕ) : ∃ B : Up, (j = 0 → B = full) ∧
      ν.real B.val = Real.exp (-(j : ℝ)) := by
    by_cases hj : j = 0
    · exact ⟨full, fun _ => rfl, by simp [hj, full]⟩
    let r := Real.exp (-(j : ℝ))
    have h₁ : 0 < r := Real.exp_pos _
    have h₂ : r < 1 := Real.exp_lt_one_iff.mpr (by
      exact neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)))
    let x := cdfQuantile ν (1 - r)
    have hx : cdf ν x = 1 - r :=
      cdf_cdfQuantile_eq_of_continuous _ hc ⟨sub_pos.mpr h₂, sub_lt_self _ h₁⟩
    refine ⟨above x, fun h => (hj h).elim, ?_⟩
    change ν.real (Ioi x) = r
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, hx]
    ring
  choose F h₀ hF using hex
  refine ⟨fun i => F i, ?_⟩
  intro A
  have aux (m : ℕ) : ∃ j ≤ m, A.val ⊆ (F j).val ∧
      (ν.real (F j).val ≤ 3 * ν.real A.val ∨ j = m) := by
    induction m with
    | zero =>
      exact ⟨0, le_rfl, by rw [h₀ _ rfl]; exact subset_univ _, Or.inr rfl⟩
    | succ m ih =>
      by_cases hh : A.val ⊆ (F (m + 1)).val
      · exact ⟨m + 1, le_rfl, hh, Or.inr rfl⟩
      obtain ⟨j, hj, hA, hb | rfl⟩ := ih
      · exact ⟨j, by omega, hA, Or.inl hb⟩
      have hsub := (A.2.1.total (F (j + 1)).2.1).resolve_left hh
      refine ⟨j, by omega, hA, Or.inl ?_⟩
      have he : ν.real (F j).val = Real.exp 1 * ν.real (F (j + 1)).val := by
        rw [hF, hF, ← Real.exp_add]
        push_cast
        congr 1
        ring
      rw [he]
      exact mul_le_mul Real.exp_one_lt_three.le (measureReal_mono hsub)
        measureReal_nonneg (by norm_num)
  obtain ⟨j, hj, hA, hb⟩ := aux k
  refine ⟨⟨j, by omega⟩, hA, hb.imp_right fun he => ?_⟩
  change n * ν.real (F j).val ≤ 1
  rw [he, hF, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact (Real.log_le_iff_le_exp hn).mp hk

private theorem Uniform.sub {μ : Measure Point} {S : Set Point} {D : ℝ}
    {n : ℕ} {x : Fin n → Point} (h : Uniform μ S D x)
    (A B : Up) (hs : rect A B ⊆ S) : Uniform μ (rect A B) D x := by
  intro C E
  have he : rect A B ∩ rect C E = S ∩ rect (meet A C) (meet B E) := by
    ext p
    exact ⟨fun h => ⟨hs h.1, ⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.2.1.1, h.2.2.1⟩, h.2.1.2, h.2.2.2⟩⟩
  rw [he]
  exact h _ _

private theorem null_cutoff {n : ℕ} {x : Fin n → Point} (t : Point)
    {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v)
    (hb : v ≤ 9 * (n * base.real (quadrant t)) + u)
    (h : Uniform base (quadrant t) (512 * Real.sqrt (v * u)) x) :
    atCutoff (List.ofFn x) t ≤ ↑(10000000 * Real.sqrt u) := by
  have hz : pairs base (quadrant t) = 0 := by
    unfold pairs base quadrant rect
    rw [← Measure.prod_restrict, cross_prod, compare_self, zero_mul]
  obtain ⟨hc, hp⟩ := h.bounds
  rw [hz, mul_zero, sub_zero] at hp
  rw [at_eq]
  split
  · exact bot_le
  · rename_i hn
    exact WithBot.coe_le_coe.mpr (upper_algebra hu (not_lt.mp hn)
      (by positivity) hb hv hc hp (pairs_abs _ _))

private theorem cover_mass {n : ℕ} {A B C D : Up}
    (h : unitLaw.real C.val ≤ 3 * unitLaw.real A.val ∨ n * unitLaw.real C.val ≤ 1)
    (h' : unitLaw.real D.val ≤ 3 * unitLaw.real B.val ∨ n * unitLaw.real D.val ≤ 1) :
    n * base.real (rect C D) ≤ 9 * (n * base.real (rect A B)) + 1 := by
  unfold rect base
  rw [measureReal_prod_prod, measureReal_prod_prod]
  have hp : 0 ≤ (n : ℝ) * (unitLaw.real A.val * unitLaw.real B.val) := by positivity
  have aux (X Y : Up) (hx : n * unitLaw.real X.val ≤ 1) :
      n * (unitLaw.real X.val * unitLaw.real Y.val) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) measureReal_le_one).trans hx
  rcases h with h | h
  · rcases h' with h' | h'
    · have he := mul_le_mul h h' measureReal_nonneg (by positivity)
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
    · linarith only [aux D C h', hp]
  · linarith only [aux C D h, hp]

private theorem null_bound {n k : ℕ} (hn : 2 ≤ n) (hk : Real.log n ≤ k)
    {u : ℝ} (hu : 1 ≤ u) :
    Good (samples n base) ((k + 1 : ℕ) * ((k + 1 : ℕ) * (1024 * Real.exp (-(16 * u)))))
      fun x => maximalThresholdedKendall (List.ofFn x) ≤ ↑(10000000 * Real.sqrt u) := by
  have hμ : regularLaw base := regular_of_ac Measure.AbsolutelyContinuous.rfl
  have hc : Continuous (cdf unitLaw) := by
    simpa [base, Measure.map_fst_prod] using hμ.2.1
  obtain ⟨F, hF⟩ := cover unitLaw hc (by exact_mod_cast (by omega : 0 < n)) hk
  let V (i j : Fin (k + 1)) := max u (n * base.real (rect (F i) (F j)))
  have hg := all_good fun i => all_good fun j =>
    uniform_bound hμ n (rect_ms (F i) (F j)) hu (le_max_left _ _) (le_max_right _ _)
  refine hg.imp le_rfl ?_
  intro x hx
  obtain ⟨a, b, _, _, he⟩ := (maximalTau_spec n x hn).2.1.1
  rw [he]
  obtain ⟨i, hi, hi'⟩ := hF (fromAt a)
  obtain ⟨j, hj, hj'⟩ := hF (fromAt b)
  refine null_cutoff (a, b) hu (le_max_left _ _)
    ?_ ((hx i j).sub _ _ (fun _ h => ⟨hi h.1, hj h.2⟩))
  apply max_le
  · exact le_add_of_nonneg_left (by positivity)
  · exact (cover_mass hi' hj').trans (add_le_add le_rfl hu)

private theorem Good.prob {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℝ} {f : Ω → Prop} (h : Good P e f) :
    1 - e ≤ P.real {x | f x} := by
  have he := measureReal_union_le (μ := P) {x | f x} {x | f x}ᶜ
  rw [union_compl_self, probReal_univ] at he
  change P.real {x | f x}ᶜ ≤ e at h
  linarith

open MathlibExt.Probability.CdfContinuityPoints

private theorem population {μ : Measure Point} (hμ : regularLaw μ) (t : Point)
    (hp : 0 < signalMass μ t) :
    μ.real (quadrant t) = signalMass μ t ∧
    pairs μ (quadrant t) = signalMass μ t ^ 2 * signalTau μ t ∧ signalTau μ t ≤ 1 := by
  have := hμ.1
  let S := {p : Point | t.1 < p.1 ∧ t.2 < p.2}
  have hne (f : Point → ℝ) (hf : Measurable f) (hc : Continuous (cdf (μ.map f))) (a : ℝ) :
      ∀ᵐ p ∂μ, f p ≠ a := by
    have h := (continuousAt_cdf_iff_measure_singleton_eq_zero
      (μ.map f) a).mp hc.continuousAt
    rw [Measure.map_apply hf (measurableSet_singleton _)] at h
    rw [ae_iff]
    simpa [preimage, Set.ofPred_mem_eq] using h
  have he : quadrant t =ᵐ[μ] S := by
    filter_upwards [hne _ measurable_fst hμ.2.1 t.1, hne _ measurable_snd hμ.2.2 t.2]
      with p hp₁ hp₂
    change (t.1 ≤ p.1 ∧ t.2 ≤ p.2) ↔ t.1 < p.1 ∧ t.2 < p.2
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 hp₁.symm, lt_of_le_of_ne h.2 hp₂.symm⟩,
      fun h => ⟨h.1.le, h.2.le⟩⟩
  have hn : μ S ≠ 0 := by
    intro h
    change 0 < (μ S).toReal at hp
    simp [h] at hp
  have hi : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure hn
  refine ⟨measureReal_congr he, ?_, (le_abs_self _).trans (tau_le_one (μ := cond μ S))⟩
  unfold pairs
  rw [Measure.restrict_congr_set he]
  change _ = μ.real S ^ 2 * kendallTau (cond μ S)
  rw [tau_eq]
  conv_rhs => rw [cross, integral_prod _ (score_int _)]
  unfold ProbabilityTheory.cond
  simp only [integral_smul_measure, smul_eq_mul, integral_const_mul, ENNReal.toReal_inv]
  rw [← integral_prod score (score_int _)]
  change cross (μ.restrict S) (μ.restrict S) =
    μ.real S ^ 2 * ((μ.real S)⁻¹ * ((μ.real S)⁻¹ * cross (μ.restrict S) (μ.restrict S)))
  change 0 < μ.real S at hp
  field_simp

private theorem signal_reject {μ : Measure Point} (hμ : regularLaw μ) {n : ℕ} (hn : 2 ≤ n)
    {t : Point} {δ u : ℝ} (ht : t ∈ consistencyThresholds μ δ)
    (hu : 1 ≤ u) (hn' : u ≤ n) (hδ : 64 * Real.sqrt ((n : ℝ) * u) < n * δ)
    (hs : 10 ^ 24 * u < n * signalMass μ t * signalTau μ t ^ 2)
    {q : WithBot ℝ} (hq : q ≤ ↑(10000000 * Real.sqrt u)) :
    Good (samples n μ) (1028 * Real.exp (-(16 * u))) fun x =>
      q < maximalThresholdedKendall (List.ofFn x) := by
  have := hμ.1
  obtain ⟨hm, hτ, h₁, h₂⟩ := ht
  obtain ⟨he, hp, ht⟩ := population hμ t hm
  have hE : 0 < n * signalMass μ t := by
    have : 0 < n := by omega
    positivity
  have hv : u ≤ n * signalMass μ t := by
    have hb := mul_le_of_le_one_right hE.le (show signalTau μ t ^ 2 ≤ 1 by nlinarith)
    linarith
  have hg := uniform_bound hμ n (rect_ms (fromAt t.1) (fromAt t.2)) hu hv
    (by rw [← he]; exact le_rfl)
  have hx := median_good (μ := μ) hn _ measurable_fst h₁ hu hn' hδ
  have hy := median_good (μ := μ) hn _ measurable_snd h₂ hu hn' hδ
  refine (hg.both (hx.both hy)).imp (by linarith) ?_
  rintro x ⟨hx, h₁, h₂⟩
  have hb := hx.bounds
  change |(obs x).real (quadrant t) - n * μ.real (quadrant t)| ≤ _ ∧
    |pairs (obs x) (quadrant t) - (n : ℝ) ^ 2 * pairs μ (quadrant t)| ≤
      _ * ((obs x).real (quadrant t) + n * μ.real (quadrant t)) at hb
  rw [he, hp, ← mul_assoc ((n : ℝ) ^ 2), ← mul_pow] at hb
  obtain ⟨hm', hscore⟩ := lower_algebra hu hE hτ ht hs hb.1 hb.2
  refine lt_of_lt_of_le ?_ ((maximalTau_spec n x hn).2.1.2
    (show atCutoff (List.ofFn x) t ∈ _ from ⟨t.1, t.2, h₁, h₂, rfl⟩))
  rw [at_eq, ite_eq_right (not_lt.mpr hm')]
  exact hq.trans_lt (WithBot.coe_lt_coe.mpr hscore)

private theorem choose_signal {μ : Measure Point} {δ u : ℝ} {n : ℕ}
    (hn : 0 < (n : ℝ)) (hu : 1 ≤ u)
    (hs : 10 ^ 24 < signalStrength μ (consistencyThresholds μ δ) / (u / n)) :
    ∃ t ∈ consistencyThresholds μ δ, 10 ^ 24 * u < n * signalMass μ t * signalTau μ t ^ 2 := by
  have hu' : 0 < u := by linarith
  let S := {r : ℝ | ∃ t ∈ consistencyThresholds μ δ,
    r = signalMass μ t * signalTau μ t ^ 2}
  have hb : 10 ^ 24 * (u / n) < sSup S := (lt_div_iff₀ (by positivity)).mp hs
  have hp : 0 < sSup S := lt_trans (by positivity) hb
  have hS : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hp
    exact lt_irrefl _ hp
  have hB : BddAbove S := by
    by_contra h
    rw [Real.sSup_of_not_bddAbove h] at hp
    exact lt_irrefl _ hp
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (lt_csSup_iff hB hS).mp hb
  refine ⟨t, ht, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hn] at h
  linarith

private theorem quantile_bound {α u : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hL : 1 ≤ Real.log n) (hu : 1 ≤ u) (he : Real.exp u = Real.log n)
    (hb : 9216 * Real.exp (-(14 * u)) ≤ α)
    {q : WithBot ℝ} (hq : nullQuantile α n q) :
    q ≤ ↑(10000000 * Real.sqrt u) := by
  let k := ⌈Real.log n⌉₊
  have hk : (↑(k + 1 : ℕ) : ℝ) ≤ 3 * Real.exp u := by
    rw [he, Nat.cast_add, Nat.cast_one]
    have h : (k : ℝ) < Real.log n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hμ : regularLaw base := regular_of_ac Measure.AbsolutelyContinuous.rfl
  by_contra! h
  have hlt := (hq base hμ base_null).2 _ h
  have hgood := (null_bound hn (Nat.le_ceil (Real.log n)) hu).prob
  have ha : (↑(k + 1 : ℕ) : ℝ) * (↑(k + 1 : ℕ) * (1024 * Real.exp (-(16 * u)))) ≤ α := by
    apply le_trans _ hb
    have hmul := mul_le_mul hk hk (by positivity) (by positivity)
    have heq : Real.exp (-(14 * u)) =
        Real.exp u * Real.exp u * Real.exp (-(16 * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(16 * u))).le]
  exact hlt.not_ge ((sub_le_sub_left ha 1).trans hgood)

private theorem median_margin {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log n) ≤ (n : ℝ) ∧
      64 * Real.sqrt ((n : ℝ) * Real.log (Real.log n)) < n * δ := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually (Real.isLittleO_log_id_atTop.bound
    (by positivity : 0 < δ ^ 2 / 8192)), hL.eventually (eventually_gt_atTop 1),
    hn.eventually (eventually_gt_atTop 0)] with n h hl hp
  change 1 < Real.log n at hl
  have hlu : 0 < Real.log (Real.log n) := Real.log_pos hl
  have hl' : 0 < Real.log n := zero_lt_one.trans hl
  change 0 < (n : ℝ) at hp
  change ‖Real.log n‖ ≤ δ ^ 2 / 8192 * ‖(n : ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl', abs_of_pos hp] at h
  have hu := Real.log_le_sub_one_of_pos hl'
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hp], ?_⟩
  rw [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 64), Real.sqrt_lt (by positivity) (by positivity)]
  have he : Real.log (Real.log n) < δ ^ 2 / 4096 * n := by
    linarith [show 0 < δ ^ 2 * n by positivity]
  linarith only [mul_lt_mul_of_pos_left he hp]

private theorem error_limit {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => b * Real.exp (-(a * Real.log (Real.log n)))) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (Real.tendsto_log_atTop.comp hL).const_mul_atTop ha
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  simpa [Function.comp_def] using h.const_mul b

/-- **Optimal detection boundary for signal-level colocalization.** At fixed level
`0 < α < 1`, samples of size `n` have product law `μₙⁿ`, where each `μₙ` is a
probability law on real pixel pairs with continuous marginal CDFs.
`signalTau` is the imported population Kendall tau of the law conditioned on
an upper signal region.

For fixed `0 < δ < 1/2`, let `Sδ` contain exactly the positive-mass thresholds
with positive conditional concordance and both marginal CDFs at least `1/2 + δ`.
If `sup_{Sδ} V T² / (log(log n) / n)` tends to positive infinity, the test that
rejects when the imported full maximal thresholded Kendall statistic exceeds
its null lower `(1 - α)`-quantile has rejection probability tending to one.
The quantile includes its atom in acceptance; rejection is strictly above it.
The imported statistic retains inclusive cutoffs, zero contributions from ties,
and negative infinity for fewer than two retained observations.

There is `c > 0` such that every sequence of measurable, possibly randomized
tests with rejection values in `[0, 1]` and level at most `α` at every sample
size under every continuous-marginal null law has a sequence of colocalization
alternatives: each law has a positive-mass upper signal region whose conditional
law is positively quadrant dependent, strictly somewhere. These alternatives have
`sup_{V > 0} V T² ≥ c log(log n) / n` eventually, and
acceptance probability at least `1 - α - εₙ` eventually, for some nonnegative
`εₙ → 0`. The alternatives may depend on the entire test sequence. The two
supremum domains differ; an empty strength domain has supremum zero.

Source: Shulei Wang, Ellen T. Arena, Kevin W. Eliceiri and Ming Yuan,
"Automated and Robust Quantification of Colocalization in Dual-Color
Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/tip.2017.2763821;
arXiv:1710.00965, Section 3, Theorem 1,
https://doi.org/10.48550/arXiv.1710.00965.
The positive-concordance restriction and fixed marginal margin are additional
page hypotheses. Limits are along natural sample sizes tending to infinity. -/
public theorem optimal_detection_boundary (α : ℝ) (hα : α ∈ Set.Ioo 0 1) :
    (∀ (δ : ℝ), δ ∈ Set.Ioo 0 (1 / 2) →
      ∀ (μ : ℕ → Measure (ℝ × ℝ)),
        (∀ n, regularLaw (μ n)) →
        ∀ (q : ℕ → WithBot ℝ), (∀ n, nullQuantile α n (q n)) →
          Tendsto (fun n => signalStrength (μ n) (consistencyThresholds (μ n) δ) /
            detectionRate n) atTop atTop →
          Tendsto (fun n => (Measure.pi fun _ : Fin n => μ n).real
            {x | q n < maximalThresholdedKendall (List.ofFn x)}) atTop (𝓝 1)) ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ ψ : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ, levelTest α ψ →
        ∃ μ : ℕ → Measure (ℝ × ℝ),
          (∀ n, regularLaw (μ n) ∧ alternativeLaw (μ n)) ∧
          ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              c * detectionRate n ≤ signalStrength (μ n) {η | 0 < signalMass (μ n) η} ∧
              1 - α - ε n ≤ ∫ x, (1 - ψ n x) ∂(Measure.pi fun _ : Fin n => μ n)
    := by
  refine ⟨?_, 1 / 36, by norm_num, fun ψ hψ => detection_lower_bound α hψ⟩
  intro δ hδ μ hμ q hq hs
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hq' := (error_limit (b := 9216) (by norm_num : (0 : ℝ) < 14)).eventually
    (gt_mem_nhds hα.1)
  have hlim := error_limit (b := 1028) (by norm_num : (0 : ℝ) < 16)
  have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_zero] at he
  refine he.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hL.eventually (eventually_ge_atTop 1),
      hu.eventually (eventually_ge_atTop 1), hq', median_margin hδ.1,
      hs.eventually (eventually_gt_atTop (10 ^ 24))] with n hn hl hum hαn hm hsn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hqb := quantile_bound hn hl hum (Real.exp_log (by linarith)) hαn.le (hq n)
    obtain ⟨t, ht, hb⟩ := choose_signal hp hum hsn
    have := (hμ n).1
    exact (signal_reject (hμ n) hn ht hum hm.1 hm.2 hb hqb).prob
  · filter_upwards with n
    have := (hμ n).1
    exact measureReal_le_one

end WantedExt.Biology.OptimalDetectionBoundaryWanted
