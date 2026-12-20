/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LearningTheory.StatisticalQuery

/-!
# Tests for the VSTAT oracle and the statistical dimension

* VSTAT answers for a constant query under a point mass: at `t = 4` and `p = 1/2` the tolerance
  is `1/4`, and at `p = 0` the floor `1/t` keeps it at `1/4`.
* The reference distribution has correlation `0` with every distribution with a square-integrable
  density, so the one-member family `{D}` has statistical dimension `∞` for `γ ≥ 0` and `0` for
  `γ < 0`.
* Every witness family bounds the dimension of the decision problem below, and enlarging the family
  of alternatives cannot lower it.
* Without alternatives, or with two point masses at distinct points, where the alternative is not
  absolutely continuous with respect to the reference, there is no witness family and the decision
  problem has dimension `0`, for every `γ`.
* The point mass at `true` against the uniform distribution on `Bool`: its density is `2` at
  `true` and `0` at `false`, so its correlation with itself is `1`; at `γ = 1/2` no `d` is
  admissible, and the decision problem has dimension `0`.
-/

namespace MathlibExtTest.Probability.LearningTheory.StatisticalQuery

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.LearningTheory.StatisticalQuery

-- The point mass at `a`, as a distribution.
private noncomputable def pointMass {X : Type*} [MeasurableSpace X] (a : X) :
    ProbabilityMeasure X :=
  ⟨Measure.dirac a, inferInstance⟩

private theorem coe_pointMass {X : Type*} [MeasurableSpace X] (a : X) :
    ((pointMass a : ProbabilityMeasure X) : Measure X) = Measure.dirac a :=
  rfl

-- The constant query `c ∈ [0, 1]`.
private def constQuery {X : Type*} [MeasurableSpace X] (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    {h : X → ℝ // Measurable h ∧ ∀ x, h x ∈ Set.Icc (0 : ℝ) 1} :=
  ⟨fun _ => c, measurable_const, fun _ => hc⟩

-- Answers to a constant query under a point mass, where `p = c`.
private theorem mem_vstatAnswers_const {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) (c v : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    v ∈ vstatAnswers (pointMass ()) ⟨t, ht⟩ (constQuery c hc) ↔
      |v - c| ≤ max (1 / t) (Real.sqrt (c * (1 - c) / t)) := by
  simp only [vstatAnswers, constQuery, coe_pointMass, Set.mem_ofPred_eq, integral_const,
    probReal_univ, one_smul]

-- At `t = 4`, the constant query `1/2` has `p = 1/2` and tolerance `1/4`.
example : (3 / 4 : ℝ) ∈ vstatAnswers (pointMass ()) ⟨4, by norm_num⟩
    (constQuery (1 / 2) ⟨by norm_num, by norm_num⟩) := by
  rw [mem_vstatAnswers_const, show ((1 / 2 : ℝ) * (1 - 1 / 2) / 4) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num [abs_of_pos]

example : (1 : ℝ) ∉ vstatAnswers (pointMass ()) ⟨4, by norm_num⟩
    (constQuery (1 / 2) ⟨by norm_num, by norm_num⟩) := by
  rw [mem_vstatAnswers_const, show ((1 / 2 : ℝ) * (1 - 1 / 2) / 4) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num [abs_of_pos]

-- At `p = 0` the square-root term vanishes and the floor `1/t` remains.
example : (1 / 4 : ℝ) ∈
    vstatAnswers (pointMass ()) ⟨4, by norm_num⟩ (constQuery 0 ⟨le_rfl, zero_le_one⟩) := by
  rw [mem_vstatAnswers_const]
  norm_num

variable {X : Type*} [MeasurableSpace X]

-- The reference distribution, as a distribution with a square-integrable density relative to
-- itself: its density is `1`.
private noncomputable def selfDensity (D : ProbabilityMeasure X) : L2DensityDistribution D :=
  ⟨D, Measure.AbsolutelyContinuous.refl _, MemLp.zero.ae_eq (by
    filter_upwards [Measure.rnDeriv_self (D : Measure X)] with x hx
    simp [hx])⟩

-- The reference distribution has correlation `0` with every distribution.
private theorem pairwiseCorrelation_selfDensity_left (D : ProbabilityMeasure X)
    (D₂ : L2DensityDistribution D) : pairwiseCorrelation D (selfDensity D) D₂ = 0 := by
  rw [pairwiseCorrelation, integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
  filter_upwards [Measure.rnDeriv_self (D : Measure X)] with x hx
  simp [selfDensity, hx]

-- The one-member family `{D}`.
private noncomputable def selfFamily (D : ProbabilityMeasure X) :
    {s : Finset (L2DensityDistribution D) // s.Nonempty} :=
  ⟨{selfDensity D}, Finset.singleton_nonempty _⟩

private theorem averageCorrelation_selfFamily (D : ProbabilityMeasure X) :
    averageCorrelation D (selfFamily D) = 0 := by
  simp [averageCorrelation, selfFamily, pairwiseCorrelation_selfDensity_left]

private theorem statisticalDimension_selfFamily (D : ProbabilityMeasure X) {γ : ℝ} (hγ : 0 ≤ γ) :
    statisticalDimension D (selfFamily D) γ = ⊤ := by
  have hρ : ∀ ℋ' : {s : Finset (L2DensityDistribution D) // s.Nonempty},
      ℋ'.1 ⊆ (selfFamily D).1 → averageCorrelation D ℋ' ≤ γ := by
    rintro ⟨s, hs⟩ h
    obtain rfl : s = {selfDensity D} :=
      (Finset.subset_singleton_iff.mp h).resolve_left hs.ne_empty
    exact (averageCorrelation_selfFamily D).le.trans hγ
  rw [statisticalDimension, eq_top_iff, ← ENat.iSup_natCast]
  exact iSup_le fun n => le_iSup₂_of_le (n + 1) ⟨n.succ_pos, fun ℋ' h _ => hρ ℋ' h⟩
    (by exact_mod_cast n.le_succ)

-- A negative bound on the average correlation admits no `d`.
example (D : ProbabilityMeasure X) {γ : ℝ} (hγ : γ < 0) :
    statisticalDimension D (selfFamily D) γ = 0 := by
  rw [statisticalDimension]
  refine le_antisymm (iSup₂_le fun d hd => ?_) bot_le
  exfalso
  have hsize : ((selfFamily D).1.card : ℝ) / d ≤ (selfFamily D).1.card :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd.1)
  have h := hd.2 (selfFamily D) subset_rfl hsize
  rw [averageCorrelation_selfFamily] at h
  linarith

-- A witness family bounds the decision problem's dimension below.
private theorem statisticalDimension_le_decision (D : ProbabilityMeasure X)
    {𝒟 : Set (ProbabilityMeasure X)} (ℋ : {s : Finset (L2DensityDistribution D) // s.Nonempty})
    (hℋ : ∀ D' ∈ ℋ.1, D'.1 ∈ 𝒟) (γ : ℝ) :
    statisticalDimension D ℋ γ ≤ decisionStatisticalDimension 𝒟 D γ :=
  ENat.forall_natCast_le_iff_le.mp fun d hd =>
    le_iSup_of_le d (le_iSup_of_le ⟨ℋ, hℋ, hd⟩ le_rfl)

-- Enlarging the family of alternatives cannot lower the dimension.
example (D : ProbabilityMeasure X) {𝒟 𝒟' : Set (ProbabilityMeasure X)} (h : 𝒟 ⊆ 𝒟') (γ : ℝ) :
    decisionStatisticalDimension 𝒟 D γ ≤ decisionStatisticalDimension 𝒟' D γ :=
  iSup_mono fun _ => iSup_le fun ⟨ℋ, hℋ, hd⟩ =>
    le_iSup_of_le ⟨ℋ, fun D' hD' => h (hℋ D' hD'), hd⟩ le_rfl

-- Distinguishing a distribution from itself has dimension `∞` for `γ ≥ 0`.
example (D : ProbabilityMeasure X) {γ : ℝ} (hγ : 0 ≤ γ) :
    decisionStatisticalDimension {D} D γ = ⊤ :=
  eq_top_iff.mpr ((statisticalDimension_selfFamily D hγ).symm.le.trans
    (statisticalDimension_le_decision D (selfFamily D)
      (fun D' hD' => by
        rw [Finset.mem_singleton.mp hD']
        exact Set.mem_singleton_iff.mpr rfl) γ))

-- No family of alternatives is a witness when none is absolutely continuous with respect to the
-- reference, so the dimension is `0` whatever `γ`: point masses at distinct points.
example (γ : ℝ) : decisionStatisticalDimension {pointMass true} (pointMass false) γ = 0 := by
  rw [decisionStatisticalDimension]
  refine le_antisymm (iSup₂_le fun d hd => ?_) bot_le
  exfalso
  obtain ⟨ℋ, hℋ, -⟩ := hd
  obtain ⟨D', hD'⟩ := ℋ.2
  have hmem : D'.1 = pointMass true := Set.mem_singleton_iff.mp (hℋ D' hD')
  have h0 : ((pointMass false : ProbabilityMeasure Bool) : Measure Bool) {true} = 0 := by
    simp [coe_pointMass]
  have h1 := D'.2.1 h0
  rw [hmem, coe_pointMass] at h1
  simp at h1

-- No alternatives: no witness family, so the dimension is `0` whatever `γ`.
example (D : ProbabilityMeasure X) (γ : ℝ) : decisionStatisticalDimension ∅ D γ = 0 := by
  rw [decisionStatisticalDimension]
  refine le_antisymm (iSup₂_le fun d hd => ?_) bot_le
  exfalso
  obtain ⟨ℋ, hℋ, -⟩ := hd
  obtain ⟨D', hD'⟩ := ℋ.2
  simpa using hℋ D' hD'

/-! The point mass at `true` against the uniform distribution on `Bool` -/

-- The uniform distribution on `Bool`.
private noncomputable def uniformBool : ProbabilityMeasure Bool :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false), ⟨by
    rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

private theorem coe_uniformBool : ((uniformBool : ProbabilityMeasure Bool) : Measure Bool) =
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) :=
  rfl

-- The point mass at `true` has density `2` at `true` and `0` at `false`.
private theorem dirac_true_eq_withDensity : (Measure.dirac true : Measure Bool) =
    ((uniformBool : ProbabilityMeasure Bool) : Measure Bool).withDensity
      fun b => if b then 2 else 0 := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton, coe_uniformBool]
  cases b <;> simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem rnDeriv_dirac_true :
    (Measure.dirac true : Measure Bool).rnDeriv (uniformBool : Measure Bool)
      =ᵐ[(uniformBool : Measure Bool)] fun b => if b then 2 else 0 := by
  rw [dirac_true_eq_withDensity]
  exact Measure.rnDeriv_withDensity _ (measurable_of_countable _)

-- The point mass at `true`, as a distribution with a square-integrable density.
private noncomputable def diracTrue : L2DensityDistribution uniformBool :=
  ⟨pointMass true, by
    rw [coe_pointMass, dirac_true_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _, by
    rw [coe_pointMass]
    exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (rnDeriv_dirac_true.mono fun b hb => by cases b <;> simp [hb]; norm_num)⟩

-- Its correlation with itself is `1`.
private theorem pairwiseCorrelation_diracTrue :
    pairwiseCorrelation uniformBool diracTrue diracTrue = 1 := by
  rw [pairwiseCorrelation, integral_congr_ae (g := fun b : Bool =>
    (((if b then 2 else 0 : ℝ≥0∞)).toReal - 1) * (((if b then 2 else 0 : ℝ≥0∞)).toReal - 1)) ?_]
  · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [Measure.real, coe_uniformBool]
    norm_num
  · filter_upwards [rnDeriv_dirac_true] with b hb
    change (((Measure.dirac true : Measure Bool).rnDeriv _ b).toReal - 1) *
      (((Measure.dirac true : Measure Bool).rnDeriv _ b).toReal - 1) = _
    rw [hb]

example : decisionStatisticalDimension {pointMass true} uniformBool (1 / 2) = 0 := by
  rw [decisionStatisticalDimension]
  refine le_antisymm (iSup₂_le fun d hd => ?_) bot_le
  obtain ⟨ℋ, hℋ, hd⟩ := hd
  -- The only witness family is `{δ_true}`.
  have hone : ∀ D' ∈ ℋ.1, D' = diracTrue := fun D' hD' =>
    Subtype.ext (Set.mem_singleton_iff.mp (hℋ D' hD'))
  have hℋ1 : ℋ.1 = {diracTrue} := by
    obtain ⟨D', hD'⟩ := ℋ.2
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hone D' hD' ▸ hD', hone⟩
  have hρ : averageCorrelation uniformBool ℋ = 1 := by
    simp [averageCorrelation, hℋ1, pairwiseCorrelation_diracTrue]
  -- Every `d` fails on `ℋ` itself, whose average correlation `1` exceeds `1/2`.
  have hsda : statisticalDimension uniformBool ℋ (1 / 2) = 0 := by
    rw [statisticalDimension]
    refine le_antisymm (iSup₂_le fun d' hd' => ?_) bot_le
    exfalso
    have hsize : (ℋ.1.card : ℝ) / d' ≤ ℋ.1.card :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd'.1)
    have h := hd'.2 ℋ subset_rfl hsize
    rw [hρ] at h
    norm_num at h
  rw [hsda] at hd
  exact hd

end MathlibExtTest.Probability.LearningTheory.StatisticalQuery
