/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Probability.OrnsteinUhlenbeck

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import MathlibExt.Probability.BrownianHittingTime
import MathlibExt.Probability.Process.BrownianBridgeBarrierCrossing
import MathlibExt.Probability.Process.BrownianStrongMarkov
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.Contiguity

/-!
# The suprathreshold Ornstein–Uhlenbeck first-passage density

`firstPassageDensity_lower_bound` proves the first-passage density lower bound of Thomas
(2011, Theorem 1).
-/

@[expose] public section

namespace WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

/-- First passage to `θ` of `X(t) = x₀ exp(-β t) + Y(t)`, with value `⊤` when
the threshold is never reached. -/
noncomputable def firstPassageTime {Ω : Type*} (β x₀ θ : ℝ)
    (Y : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω => x₀ * exp (-β * (t : ℝ)) + Y t ω) {θ} 0

private noncomputable def brownianClock (β : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (exp (2 * β * t) - 1).toNNReal

private noncomputable def ouTime (β : ℝ) (s : ℝ≥0) : ℝ≥0 :=
  (log (1 + s) / (2 * β)).toNNReal

private lemma brownianClock_coe {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    (brownianClock β t : ℝ) = exp (2 * β * t) - 1 :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

private lemma ouTime_coe {β : ℝ} (hβ : 0 < β) (s : ℝ≥0) :
    (ouTime β s : ℝ) = log (1 + s) / (2 * β) :=
  Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg (by simp)) (by positivity))

private lemma exp_ouTime {β : ℝ} (hβ : 0 < β) (s : ℝ≥0) :
    exp (2 * β * ouTime β s) = 1 + s := by
  rw [ouTime_coe hβ, mul_div_cancel₀ _ (by positivity : 2 * β ≠ 0),
    Real.exp_log (by positivity)]

private lemma ouTime_brownianClock {β : ℝ} (hβ : 0 < β) (t : ℝ≥0) :
    ouTime β (brownianClock β t) = t := by
  apply NNReal.eq
  rw [ouTime_coe hβ, brownianClock_coe hβ, show
    1 + (exp (2 * β * t) - 1) = exp (2 * β * t) by ring, Real.log_exp,
    mul_div_cancel_left₀ _ (by positivity : 2 * β ≠ 0)]

private lemma brownianClock_ouTime {β : ℝ} (hβ : 0 < β) (s : ℝ≥0) :
    brownianClock β (ouTime β s) = s := by
  apply NNReal.eq
  rw [brownianClock_coe hβ, exp_ouTime hβ]
  ring

private lemma brownianClock_monotone (β : ℝ) (hβ : 0 < β) : Monotone (brownianClock β) := by
  intro s t hst
  change (brownianClock β s : ℝ) ≤ brownianClock β t
  rw [brownianClock_coe hβ, brownianClock_coe hβ]
  gcongr

private lemma ouTime_monotone (β : ℝ) (hβ : 0 < β) : Monotone (ouTime β) := by
  intro s t hst
  change (ouTime β s : ℝ) ≤ ouTime β t
  rw [ouTime_coe hβ, ouTime_coe hβ]
  gcongr

private noncomputable def brownianOfOU {Ω : Type*} (β σ : ℝ) (Y : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  fun s ω => (sqrt (2 * β) / σ) * exp (β * ouTime β s) * Y (ouTime β s) ω

private lemma brownianOfOU_continuous {Ω : Type*} {β σ : ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (Y · ω)) (ω : Ω) :
    Continuous (brownianOfOU β σ Y · ω) := by
  have hc : Continuous (ouTime β) := by
    unfold ouTime
    refine continuous_real_toNNReal.comp ((continuousOn_log.comp_continuous ?_ ?_).div_const _)
    · fun_prop
    · intro s
      exact ne_of_gt (by positivity)
  unfold brownianOfOU
  exact ((continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (NNReal.continuous_coe.comp hc))))).mul ((hcont ω).comp hc)

private lemma brownianOfOU_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsOrnsteinUhlenbeckFromZero β σ Y P) (hcont : ∀ ω, Continuous (Y · ω)) :
    IsBrownianReal (brownianOfOU β σ Y) P := by
  refine ⟨?_, ae_of_all _ (brownianOfOU_continuous hcont)⟩
  have hG : IsGaussianProcess (brownianOfOU β σ Y) P :=
    (hY.isGaussianProcess.comp_right (ouTime β)).smul
      (fun s => sqrt (2 * β) / σ * exp (β * ouTime β s))
  apply hG.isPreBrownianReal_of_covariance
  · intro s
    unfold brownianOfOU
    rw [integral_const_mul, hY.integral_eval, mul_zero]
  · intro s t hst
    have huv : (ouTime β s : ℝ) ≤ ouTime β t :=
      NNReal.coe_le_coe.mpr (ouTime_monotone β hβ hst)
    have hexp₁ :
        exp (β * ouTime β s) * exp (β * ouTime β t) *
          exp (-β * ((ouTime β t : ℝ) - ouTime β s)) = 1 + (s : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← exp_ouTime hβ s]
      congr 1
      ring
    have hexp₂ :
        exp (β * ouTime β s) * exp (β * ouTime β t) *
          exp (-β * ((ouTime β t : ℝ) + ouTime β s)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    unfold brownianOfOU
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hY.covariance_eval, ouCovariance, abs_of_nonneg (sub_nonneg.mpr huv)]
    have hsquare : (sqrt (2 * β) / σ) ^ 2 * (σ ^ 2 / (2 * β)) = 1 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    calc
      _ = (sqrt (2 * β) / σ) ^ 2 * (σ ^ 2 / (2 * β)) *
          (exp (β * ouTime β s) * exp (β * ouTime β t) *
            exp (-β * ((ouTime β t : ℝ) - ouTime β s)) -
           exp (β * ouTime β s) * exp (β * ouTime β t) *
            exp (-β * ((ouTime β t : ℝ) + ouTime β s))) := by ring
      _ = s := by rw [hsquare, hexp₁, hexp₂]; ring

private noncomputable def boundary (β σ x₀ θ : ℝ) (s : ℝ≥0) : ℝ :=
  (sqrt (2 * β) / σ) * (θ * sqrt (1 + s) - x₀)

private noncomputable def boundaryHittingTime {Ω : Type*} (b : ℝ≥0 → ℝ)
    (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun s ω => B s ω - b s) {0} 0

private lemma hittingAfter_zero_le_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous (X · ω)) (a : ℝ) (t : ℝ≥0) :
    hittingAfter X {a} 0 ω ≤ (t : WithTop ℝ≥0) ↔ ∃ s ≤ t, X s ω = a := by
  constructor
  · intro ht
    have hne : hittingAfter X {a} 0 ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
    have hex : ∃ s, (0 : ℝ≥0) ≤ s ∧ X s ω ∈ ({a} : Set ℝ) := by
      by_contra! hn
      exact hne (hittingAfter_eq_top_iff.2 hn)
    have hclosed : IsClosed {s : ℝ≥0 | 0 ≤ s ∧ X s ω ∈ ({a} : Set ℝ)} :=
      isClosed_Ici.inter (isClosed_singleton.preimage hX)
    have hmem := hclosed.csInf_mem hex (OrderBot.bddBelow _)
    rw [hittingAfter, ite_eq_left hex, WithTop.coe_le_coe] at ht
    exact ⟨_, ht, hmem.2⟩
  · rintro ⟨s, hs, hval⟩
    exact (hittingAfter_le_of_mem (u := X) (ω := ω) (n := 0) zero_le
      (Set.mem_singleton_iff.mpr hval)).trans (WithTop.coe_le_coe.mpr hs)

private lemma boundaryHittingTime_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ} (hb : Continuous b)
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime (Filtration.natural B fun s => (hm s).stronglyMeasurable)
      (boundaryHittingTime b B) := by
  let ℱ := Filtration.natural B fun s => (hm s).stronglyMeasurable
  have hA := Filtration.stronglyAdapted_natural (fun s => (hm s).stronglyMeasurable)
  intro t
  let I := Icc (0 : ℝ≥0) t
  let : Nonempty I := ⟨⟨0, le_rfl, zero_le⟩⟩
  let d : ℕ → I := TopologicalSpace.denseSeq I
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq I
  have heq (ω : Ω) : boundaryHittingTime b B ω ≤ (t : WithTop ℝ≥0) ↔
      ∀ n : ℕ, ∃ k : ℕ, dist 0 (B (d k) ω - b (d k)) < 1 / ((n : ℝ) + 1) := by
    let f : I → ℝ := fun s => B s ω - b s
    have hdiff : Continuous (fun s => B s ω - b s) := (hc ω).sub hb
    have hf : Continuous f := hdiff.comp continuous_subtype_val
    rw [boundaryHittingTime, hittingAfter_zero_le_iff
      (X := fun s ω => B s ω - b s) hdiff]
    have hr : (∃ s ≤ t, B s ω - b s = 0) ↔ 0 ∈ range f :=
      ⟨fun ⟨s, hs, he⟩ => ⟨⟨s, zero_le, hs⟩, he⟩, fun ⟨s, he⟩ => ⟨s, s.2.2, he⟩⟩
    rw [hr, ← Metric.mem_closure_range_iff_nat]
    change 0 ∈ range f ↔ 0 ∈ closure (range (f ∘ d))
    rw [range_comp]
    exact ⟨fun h => hf.range_subset_closure_image_dense hd h,
      fun h => closure_minimal (image_subset_range _ _) (isCompact_range hf).isClosed h⟩
  change MeasurableSet[ℱ t] {ω | boundaryHittingTime b B ω ≤ (t : WithTop ℝ≥0)}
  simp_rw [heq, ofPred_forall, ofPred_exists]
  refine .iInter fun n => .iUnion fun k => ?_
  have hmk : Measurable[ℱ t] (B (d k)) :=
    (hA (d k)).measurable.mono (ℱ.mono (d k).2.2) le_rfl
  have hf : Measurable (fun x : ℝ => dist 0 (x - b (d k))) := by fun_prop
  exact hmk (hf measurableSet_Iio)

private lemma boundaryHittingTime_attained {Ω : Type*}
    {B : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ} (hb : Continuous b) {ω : Ω}
    (hc : Continuous (B · ω)) {t : ℝ≥0}
    (ht : boundaryHittingTime b B ω = (t : WithTop ℝ≥0)) : B t ω = b t := by
  have hdiff : Continuous (fun s => B s ω - b s) := hc.sub hb
  obtain ⟨s, hs, hval⟩ := (hittingAfter_zero_le_iff
    (X := fun s ω => B s ω - b s) hdiff 0 t).mp ht.le
  have hs' : boundaryHittingTime b B ω ≤ (s : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem zero_le (Set.mem_singleton_iff.mpr hval)
  rw [ht, WithTop.coe_le_coe] at hs'
  rwa [le_antisymm hs hs', sub_eq_zero] at hval

private lemma measure_boundaryHittingTime_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ}
    (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    (hb : Continuous b) (hb₀ : b 0 < 0) (t : ℝ≥0) :
    P {ω | boundaryHittingTime b B ω = (t : WithTop ℝ≥0)} = 0 := by
  refine measure_mono_null (t := {ω | B t ω = b t})
    (fun ω hω => boundaryHittingTime_attained hb (hc ω) hω) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    simpa only [mem_ofPred_eq, hω] using ne_of_gt hb₀
  · have := nullSingletonClass_gaussianReal (μ := 0) ht
    convert (hB.hasLaw_eval t).measure_eq
      (p := fun x => x = b t) (measurableSet_singleton (b t)) using 1
    exact (measure_singleton (b t)).symm

private noncomputable def truncatedHit {Ω : Type*} (b : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (R : ℝ≥0) : Ω → ℝ≥0 :=
  fun ω => (min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0)).untopA

private lemma truncatedHit_coe {Ω : Type*} (b : ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (R : ℝ≥0) (ω : Ω) :
    (truncatedHit b B R ω : WithTop ℝ≥0) = min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0) :=
  by
    unfold truncatedHit
    have hne : min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    generalize min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0) = s at hne ⊢
    cases s using WithTop.recTopCoe with
    | top => exact (hne rfl).elim
    | coe s => rfl

private lemma boundaryHittingTime_lt_of_lt {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    {b : ℝ≥0 → ℝ} (hb : Continuous b) {ω : Ω} (hc : Continuous (B · ω))
    (h₀ : b 0 < B 0 ω) {t : ℝ≥0} (ht : B t ω < b t) :
    boundaryHittingTime b B ω < (t : WithTop ℝ≥0) := by
  have hdiff : Continuous (fun s => B s ω - b s) := hc.sub hb
  obtain ⟨s, hs, he⟩ :=
    intermediate_value_Icc' zero_le hdiff.continuousOn
      (show (0 : ℝ) ∈ Icc (B t ω - b t) (B 0 ω - b 0) from
        ⟨sub_nonpos.mpr ht.le, sub_nonneg.mpr h₀.le⟩)
  have hst : s < t := lt_of_le_of_ne hs.2 (fun h => (sub_ne_zero.mpr ht.ne) (h ▸ he))
  exact (hittingAfter_le_of_mem (u := fun s ω => B s ω - b s) (n := 0) (ω := ω)
    zero_le (Set.mem_singleton_iff.mpr he)).trans_lt (WithTop.coe_lt_coe.mpr hst)

-- Disintegrate an endpoint test supported strictly below the boundary at the first hit.
private lemma lintegral_endpoint_eq_lintegral_hit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω))
    (hb : Continuous b) (hb₀ : b 0 < 0) {t R : ℝ≥0} (htR : t ≤ R)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hzero : ∀ x, b t ≤ x → φ x = 0) :
    (∫⁻ ω, φ (B t ω) ∂P) =
      ∫⁻ s in Iio t, (∫⁻ z, φ (b s + z) ∂(gaussianReal 0 (t - s)))
        ∂(P.map (truncatedHit b B R)) := by
  let ℱ := Filtration.natural B fun s => (hm s).stronglyMeasurable
  let τ (ω : Ω) := min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0)
  let S := truncatedHit b B R
  have hτ : IsStoppingTime ℱ τ :=
    (boundaryHittingTime_isStoppingTime hb hm hc).min (isStoppingTime_const ℱ R)
  have hScoe (ω : Ω) : (S ω : WithTop ℝ≥0) = τ ω := truncatedHit_coe b B R ω
  have hS₀ : Measurable[hτ.measurableSpace] S := hτ.measurable.untopA
  have hS : Measurable S := hτ.measurable'.untopA
  have hfin : {ω | τ ω ≠ ⊤} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true, ← hScoe]
    exact WithTop.coe_ne_top
  have hMarkov := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.strongMarkov
    hB hm hc hτ (by rw [hfin, measure_univ]; exact one_ne_zero)
  rw [hfin, cond_univ] at hMarkov
  let W (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun s => B (S ω + s) ω - B (S ω) ω, ((hc ω).comp
      (continuous_const.add continuous_id)).sub continuous_const⟩
  have hWb : IsBrownianReal (fun s ω => W ω s) P := hMarkov.1
  have hW₀ : Measurable[MeasurableSpace.comap (fun ω s => W ω s) inferInstance] W := by
    let mW : MeasurableSpace Ω := MeasurableSpace.comap (fun ω s => W ω s) inferInstance
    change @Measurable Ω _ mW _ W
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    exact (measurable_pi_apply s).comp (Measurable.of_comap_le le_rfl)
  have hW : Measurable W := by
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    have hj := measurable_uncurry_of_continuous_of_measurable hc hm
    exact (hj.comp ((hS.add_const s).prodMk measurable_id)).sub
      (hj.comp (hS.prodMk measurable_id))
  have hind : IndepFun S W P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro U V hU hV
    have hi := hMarkov.2.symm
    rw [Indep_iff] at hi
    exact hi _ _ (hS₀ hU) (hW₀ hV)
  have hmap : P.map (fun ω => (S ω, W ω)) = (P.map S).prod (P.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hW.aemeasurable).1 hind
  let q : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0∞ :=
    (Prod.fst ⁻¹' Iio t).indicator (fun p => φ (b p.1 + p.2 (t - p.1)))
  have hq : Measurable q := by
    have hev : Continuous (fun p : ℝ≥0 × C(ℝ≥0, ℝ) => p.2 (t - p.1)) :=
      continuous_eval.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))
    have hg : Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) => φ (b p.1 + p.2 (t - p.1))) :=
      hφ.comp ((hb.comp continuous_fst).add hev).measurable
    simpa [q] using hg.indicator (measurableSet_Iio.preimage measurable_fst)
  have heq : (fun ω => φ (B t ω)) =ᵐ[P] fun ω => q (S ω, W ω) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    have h₀ : b 0 < B 0 ω := hω ▸ hb₀
    by_cases hSlt : S ω < t
    · have hτlt : τ ω < (t : WithTop ℝ≥0) := by
        rw [← hScoe, WithTop.coe_lt_coe]
        exact hSlt
      have hhitlt : boundaryHittingTime b B ω < (t : WithTop ℝ≥0) :=
        (min_lt_iff.mp hτlt).resolve_right (not_lt.mpr (WithTop.coe_le_coe.mpr htR))
      have hτeq : boundaryHittingTime b B ω = (S ω : WithTop ℝ≥0) := by
        rw [hScoe, show τ ω = min (boundaryHittingTime b B ω) (R : WithTop ℝ≥0) from rfl,
          min_eq_left (hhitlt.le.trans (WithTop.coe_le_coe.mpr htR))]
      have hhit := boundaryHittingTime_attained hb (hc ω) hτeq
      dsimp only [q]
      rw [indicator_of_mem (show (S ω, W ω) ∈ Prod.fst ⁻¹' Iio t from hSlt)]
      change φ (B t ω) = φ (b (S ω) + (B (S ω + (t - S ω)) ω - B (S ω) ω))
      rw [add_tsub_cancel_of_le hSlt.le, hhit, add_comm, sub_add_cancel]
    · have hle : b t ≤ B t ω := by
        by_contra! hlt
        have hhit := boundaryHittingTime_lt_of_lt hb (hc ω) h₀ hlt
        apply hSlt
        apply WithTop.coe_lt_coe.mp
        rw [hScoe]
        exact (min_le_left _ _).trans_lt hhit
      rw [hzero _ hle]
      dsimp only [q]
      rw [indicator_of_notMem (show (S ω, W ω) ∉ Prod.fst ⁻¹' Iio t from hSlt)]
  rw [lintegral_congr_ae heq, ← lintegral_map hq (hS.prodMk hW), hmap,
    lintegral_prod _ hq.aemeasurable]
  have hsec (s : ℝ≥0) :
      (∫⁻ p, q (s, p) ∂P.map W) =
        (Iio t).indicator (fun u => ∫⁻ z, φ (b u + z) ∂gaussianReal 0 (t - u)) s := by
    by_cases hs : s ∈ Iio t
    · have hφs : Measurable (fun z => φ (b s + z)) :=
        hφ.comp (measurable_const.add measurable_id)
      simp only [q, mem_preimage, hs, indicator_of_mem]
      exact (lintegral_map (hφs.comp (ContinuousMap.measurable_eval (t - s))) hW).trans
        ((hWb.hasLaw_eval (t - s)).lintegral_comp hφs.aemeasurable)
    · simp [q, hs]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Iio]

private noncomputable def tiltedTail (m y : ℝ) : ℝ → ℝ≥0∞ :=
  (Iio y).indicator (fun z => ENNReal.ofReal (exp (m * (z - y))))

private lemma measurable_tiltedTail (m y : ℝ) : Measurable (tiltedTail m y) :=
  Measurable.indicator (by fun_prop) measurableSet_Iio

private lemma lintegral_tiltedTail (m y a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫⁻ z, tiltedTail m y (a + z) ∂gaussianReal 0 v) =
      ENNReal.ofReal (exp (m * (a - y) + m ^ 2 * v / 2) *
        cdf (gaussianReal 0 1) ((y - a - m * v) / sqrt (v : ℝ))) := by
  let c := ENNReal.ofReal (exp (m * (a - y) + m ^ 2 * v / 2))
  let w (z : ℝ) := ENNReal.ofReal (exp (m * z - m ^ 2 * v / 2))
  have hdecomp (z : ℝ) :
      tiltedTail m y (a + z) = c * (Iio (y - a)).indicator w z := by
    by_cases hz : z < y - a
    · have hzy : a + z < y := by linarith
      rw [tiltedTail, indicator_of_mem hzy, indicator_of_mem hz]
      dsimp [c, w]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      congr 2
      ring
    · have hzy : ¬a + z < y := by linarith [not_lt.mp hz]
      rw [tiltedTail, indicator_of_notMem hzy, indicator_of_notMem hz, mul_zero]
  simp_rw [hdecomp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Iio,
    ← withDensity_apply _ measurableSet_Iio,
    MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp,
    ← ofReal_measureReal (μ := gaussianReal (m * v) v), measureReal_Iio_gaussianReal _ _ hv]
  exact (ENNReal.ofReal_mul (by positivity)).symm

private noncomputable def sqrtBoundary (a c t : ℝ) : ℝ := a * sqrt (1 + t) - c

private noncomputable def sqrtBoundarySlope (a t : ℝ) : ℝ := a / (2 * sqrt (1 + t))

private noncomputable def sqrtBoundaryKernel (a c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let t := p.1
  let s := p.2
  let v := sqrtBoundarySlope a t
  exp (v * (sqrtBoundary a c s - sqrtBoundary a c t) + v ^ 2 * (t - s) / 2) *
    cdf (gaussianReal 0 1)
      (a * (t - s) ^ (3 / 2 : ℝ) / (2 * sqrt (1 + t) * (sqrt (1 + t) + sqrt (1 + s)) ^ 2))

private lemma sqrtBoundaryKernel_diag (a c s : ℝ) : sqrtBoundaryKernel a c (s, s) = 1 / 2 := by
  simp [sqrtBoundaryKernel, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
    cdf_gaussianReal_zero]

private lemma sqrtBoundaryKernel_contDiffOn (a c : ℝ) :
    ContDiffOn ℝ 1 (sqrtBoundaryKernel a c) (Ioi (-1 : ℝ) ×ˢ Ioi (-1 : ℝ)) := by
  let D := Ioi (-1 : ℝ) ×ˢ Ioi (-1 : ℝ)
  have ht (p : ℝ × ℝ) (hp : p ∈ D) : 0 < 1 + p.1 := by
    have := hp.1
    change -1 < p.1 at this
    linarith
  have hs (p : ℝ × ℝ) (hp : p ∈ D) : 0 < 1 + p.2 := by
    have := hp.2
    change -1 < p.2 at this
    linarith
  have hr₁ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sqrt (1 + p.1)) D :=
    (contDiffOn_const.add contDiff_fst.contDiffOn).sqrt (fun p hp => (ht p hp).ne')
  have hr₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sqrt (1 + p.2)) D :=
    (contDiffOn_const.add contDiff_snd.contDiffOn).sqrt (fun p hp => (hs p hp).ne')
  have hv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sqrtBoundarySlope a p.1) D :=
    contDiffOn_const.div (contDiffOn_const.mul hr₁)
      (fun p hp => mul_ne_zero (by norm_num) (sqrt_pos.2 (ht p hp)).ne')
  have hbt : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sqrtBoundary a c p.1) D :=
    (contDiffOn_const.mul hr₁).sub contDiffOn_const
  have hbs : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => sqrtBoundary a c p.2) D :=
    (contDiffOn_const.mul hr₂).sub contDiffOn_const
  have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hp : ContDiff ℝ 1 (fun x : ℝ => x ^ (3 / 2 : ℝ)) :=
    Real.contDiff_rpow_const_of_le (n := 1) (by norm_num)
  have hz : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a * (p.1 - p.2) ^ (3 / 2 : ℝ) /
      (2 * sqrt (1 + p.1) * (sqrt (1 + p.1) + sqrt (1 + p.2)) ^ 2)) D := by
    refine (contDiffOn_const.mul (hp.comp hd).contDiffOn).div
      ((contDiffOn_const.mul hr₁).mul ((hr₁.add hr₂).pow 2)) ?_
    intro p hp
    have := sqrt_pos.2 (ht p hp)
    have := sqrt_pos.2 (hs p hp)
    positivity
  have hΦ : ContDiff ℝ 1 (fun x => cdf (gaussianReal 0 1) x) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hasDerivAt_stdNormal_cdf x).differentiableAt, ?_⟩
    have h : deriv (fun x => cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 :=
      funext fun x => (hasDerivAt_stdNormal_cdf x).deriv
    rw [h]
    unfold gaussianPDFReal
    fun_prop
  exact ((hv.mul (hbs.sub hbt)).add
    (((hv.pow 2).mul hd.contDiffOn).div_const 2)).exp.mul
    (hΦ.contDiffOn.comp hz (mapsTo_univ _ _))

private lemma sqrtBoundaryKernel_eq (a c : ℝ) {t s : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    sqrtBoundaryKernel a c (t, s) =
      exp (sqrtBoundarySlope a t * (sqrtBoundary a c s - sqrtBoundary a c t) +
        sqrtBoundarySlope a t ^ 2 * (t - s) / 2) *
      cdf (gaussianReal 0 1)
        ((sqrtBoundary a c t - sqrtBoundary a c s - sqrtBoundarySlope a t * (t - s)) /
          sqrt (t - s)) := by
  dsimp only [sqrtBoundaryKernel]
  congr 2
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have h₁ : 0 < sqrt (1 + t) := sqrt_pos.2 (by linarith)
  have h₂ : 0 < sqrt (1 + s) := sqrt_pos.2 (by linarith)
  have hsum : 0 < sqrt (1 + t) + sqrt (1 + s) := add_pos h₁ h₂
  have hsquare : (sqrt (1 + t) - sqrt (1 + s)) * (sqrt (1 + t) + sqrt (1 + s)) = t - s := by
    nlinarith [sq_sqrt (show 0 ≤ 1 + t by linarith), sq_sqrt (show 0 ≤ 1 + s by linarith)]
  have hpow : (t - s) ^ (3 / 2 : ℝ) = (t - s) * sqrt (t - s) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hΔ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hdiff : sqrt (1 + t) - sqrt (1 + s) = (t - s) / (sqrt (1 + t) + sqrt (1 + s)) :=
    (eq_div_iff hsum.ne').2 hsquare
  have hroot : sqrt (t - s) ^ 2 = t - s := sq_sqrt hΔ.le
  rw [hpow, sqrtBoundary, sqrtBoundary, sqrtBoundarySlope, show
    (a * sqrt (1 + t) - c) - (a * sqrt (1 + s) - c) =
      a * (sqrt (1 + t) - sqrt (1 + s)) by ring, hdiff]
  have he : (t - s) / sqrt (t - s) = sqrt (t - s) := by
    rw [div_eq_iff (sqrt_pos.2 hΔ).ne']
    nlinarith
  have hrecip : 1 / (sqrt (1 + t) + sqrt (1 + s)) - 1 / (2 * sqrt (1 + t)) =
      (sqrt (1 + t) - sqrt (1 + s)) /
        (2 * sqrt (1 + t) * (sqrt (1 + t) + sqrt (1 + s))) := by
    field_simp
    ring
  symm
  calc
    _ = (a * (1 / (sqrt (1 + t) + sqrt (1 + s)) - 1 / (2 * sqrt (1 + t)))) *
        ((t - s) / sqrt (t - s)) := by ring
    _ = _ := by
      rw [hrecip, hdiff, he]
      field_simp [h₁.ne', hsum.ne']

-- Freezing the first argument at the second one removes the jump at the diagonal.
private lemma differentiableAt_integral_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {R t : ℝ} (ht : t ∈ Ioo 0 R)
    {S : Ω → ℝ} (hS : Measurable S) (hSb : ∀ ω, S ω ∈ Icc 0 R)
    (hSatom : P {ω | S ω = t} = 0) {k : ℝ × ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Ioi (-1 : ℝ) ×ˢ Ioi (-1 : ℝ))) :
    DifferentiableAt ℝ (fun x => ∫ ω, k (max x (S ω), S ω) ∂P) t := by
  let D := Ioi (-1 : ℝ) ×ˢ Ioi (-1 : ℝ)
  let J := Icc (0 : ℝ) R
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_Ioi
  have hsub : J ×ˢ J ⊆ D := by
    intro p hp
    exact ⟨show -1 < p.1 by linarith [hp.1.1], show -1 < p.2 by linarith [hp.2.1]⟩
  have hdiff (p : ℝ × ℝ) (hp : p ∈ J ×ˢ J) : DifferentiableAt ℝ k p :=
    ((hk p (hsub hp)).contDiffAt (hD.mem_nhds (hsub hp))).differentiableAt one_ne_zero
  have hcompact : IsCompact (J ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    ((hk.continuousOn_fderiv_of_isOpen hD le_rfl).mono hsub)
  have hlip : LipschitzOnWith C.toNNReal k (J ×ˢ J) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).lipschitzOnWith_of_nnNorm_fderiv_le hdiff
      (fun p hp => NNReal.coe_le_coe.mp ((hC p hp).trans (Real.le_coe_toNNReal C)))
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hmaps (x : ℝ) (hx : x ∈ J) (ω : Ω) : (max x (S ω), S ω) ∈ J ×ˢ J :=
    ⟨⟨hx.1.trans (le_max_left _ _), max_le hx.2 (hSb ω).2⟩, hSb ω⟩
  have hm (x : ℝ) (hx : x ∈ J) : Measurable (fun ω => k (max x (S ω), S ω)) := by
    let A : Ω → J := fun ω => ⟨S ω, hSb ω⟩
    have hA : Measurable A := hS.subtype_mk
    have hcont : Continuous (fun s : J => (max x (s : ℝ), (s : ℝ))) :=
      (continuous_const.max continuous_subtype_val).prodMk continuous_subtype_val
    have hkcont : Continuous (k ∘ fun s : J => (max x (s : ℝ), (s : ℝ))) :=
      hk.continuousOn.comp_continuous hcont (fun s => hsub
        ⟨⟨hx.1.trans (le_max_left _ _), max_le hx.2 s.2.2⟩, s.2⟩)
    exact hkcont.measurable.comp hA
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hk.continuousOn.mono hsub)
  have hint : Integrable (fun ω => k (max t (S ω), S ω)) P :=
    Integrable.of_bound (hm t ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable M
      (ae_of_all _ fun ω => hM _ (hmaps t ⟨ht.1.le, ht.2.le⟩ ω))
  let k' (ω : Ω) := (Iio t).indicator
    (fun s => fderiv ℝ k (t, s) (1, 0)) (S ω)
  have hk' : Measurable k' :=
    (((measurable_fderiv_apply_const ℝ k (1, 0)).comp
      (measurable_const.prodMk measurable_id)).indicator measurableSet_Iio).comp hS
  have h_lip (ω : Ω) : LipschitzOnWith C.toNNReal (fun x => k (max x (S ω), S ω)) J := by
    have hp : LipschitzWith 1 (fun x : ℝ => (max x (S ω), S ω)) :=
      by simpa only [mul_one, Function.comp_def, id_eq] using
        (LipschitzWith.prodMk_right (S ω)).comp (LipschitzWith.id.max_const (S ω))
    simpa only [mul_one, Function.comp_def] using
      hlip.comp hp.lipschitzOnWith (fun _ hx => hmaps _ hx ω)
  have hne : ∀ᵐ ω ∂P, S ω ≠ t := ae_iff.mpr (by simpa using hSatom)
  have hpoint : ∀ᵐ ω ∂P, HasDerivAt (fun x => k (max x (S ω), S ω)) (k' ω) t := by
    filter_upwards [hne] with ω hω
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · have hpair : HasDerivAt (fun x => (x, S ω)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
      have h := (hdiff (t, S ω) ⟨⟨ht.1.le, ht.2.le⟩, hSb ω⟩).hasFDerivAt.comp_hasDerivAt t hpair
      rw [show k' ω = fderiv ℝ k (t, S ω) (1, 0) from
        indicator_of_mem (show S ω ∈ Iio t from hlt) _]
      exact h.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hlt] with x hx
        exact congrArg (fun y => k (y, S ω)) (max_eq_left (le_of_lt hx)))
    · rw [show k' ω = 0 from indicator_of_notMem (show S ω ∉ Iio t from not_lt_of_gt hgt) _]
      exact (hasDerivAt_const t (k (S ω, S ω))).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hgt] with x hx
        exact congrArg (fun y => k (y, S ω)) (max_eq_right (le_of_lt hx)))
  have hbound : Integrable (fun _ : Ω => (C.toNNReal : ℝ)) P := integrable_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_lip hJ
    (mem_of_superset hJ fun x hx => (hm x hx).aestronglyMeasurable) hint
    hk'.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.nnabs_coe] using h_lip ω)
    hbound hpoint).2.differentiableAt

private lemma truncatedHit_lt_iff {Ω : Type*} {b : ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {t R : ℝ≥0} (htR : t ≤ R) (ω : Ω) :
    truncatedHit b B R ω < t ↔ boundaryHittingTime b B ω < (t : WithTop ℝ≥0) := by
  rw [← WithTop.coe_lt_coe, truncatedHit_coe, min_lt_iff]
  exact or_iff_left (not_lt_of_ge (WithTop.coe_le_coe.mpr htR))

private lemma truncatedHit_eq_iff {Ω : Type*} {b : ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {t R : ℝ≥0} (htR : t < R) (ω : Ω) :
    truncatedHit b B R ω = t ↔ boundaryHittingTime b B ω = (t : WithTop ℝ≥0) := by
  rw [← WithTop.coe_inj, truncatedHit_coe]
  rcases le_total (boundaryHittingTime b B ω) (R : WithTop ℝ≥0) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact iff_of_false ((fun he => htR.ne' (WithTop.coe_inj.mp he))) (fun hEq =>
      (not_le_of_gt (WithTop.coe_lt_coe.mpr htR)) (hEq ▸ h))

private lemma differentiableAt_sqrtBoundary_hittingCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω))
    {a c : ℝ} (hac : a < c) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun x : ℝ =>
      (P {ω | boundaryHittingTime (fun s => sqrtBoundary a c s) B ω ≤
        (x.toNNReal : WithTop ℝ≥0)}).toReal) t := by
  let b : ℝ≥0 → ℝ := fun s => sqrtBoundary a c s
  have hb : Continuous b := by unfold b sqrtBoundary; fun_prop
  have hb₀ : b 0 < 0 := by simpa [b, sqrtBoundary] using sub_neg.mpr hac
  let τ := boundaryHittingTime b B
  let R : ℝ≥0 := (t + 1).toNNReal
  have hR : (R : ℝ) = t + 1 := Real.coe_toNNReal _ (by linarith)
  have htR : t ∈ Ioo (0 : ℝ) (R : ℝ) := ⟨ht, by rw [hR]; linarith⟩
  let S := truncatedHit b B R
  have hstop := boundaryHittingTime_isStoppingTime hb hm hc
  have hS : Measurable S :=
    (hstop.min (isStoppingTime_const (Filtration.natural B fun s => (hm s).stronglyMeasurable)
      R)).measurable'.untopA
  have hSb (ω : Ω) : (S ω : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) := by
    refine ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp ?_)⟩
    rw [show (S ω : WithTop ℝ≥0) = _ from truncatedHit_coe b B R ω]
    exact min_le_right _ _
  have hSatom (x : ℝ) (hx : x ∈ Ioo 0 (R : ℝ)) : P {ω | (S ω : ℝ) = x} = 0 := by
    have hxcoe : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx.1.le
    have hlt : x.toNNReal < R := NNReal.coe_lt_coe.mp (by rw [hxcoe]; exact hx.2)
    have hEq : {ω | (S ω : ℝ) = x} =
        {ω | boundaryHittingTime b B ω = (x.toNNReal : WithTop ℝ≥0)} := by
      ext ω
      change (S ω : ℝ) = x ↔ boundaryHittingTime b B ω = (x.toNNReal : WithTop ℝ≥0)
      rw [← truncatedHit_eq_iff hlt]
      exact ⟨fun h => NNReal.eq (h.trans hxcoe.symm),
        fun h => congrArg NNReal.toReal h |>.trans hxcoe⟩
    rw [hEq]
    exact measure_boundaryHittingTime_eq_zero hB hc hb hb₀ _
  let k := sqrtBoundaryKernel a c
  have hk := sqrtBoundaryKernel_contDiffOn a c
  let J (x : ℝ) := ∫ ω, k (max x (S ω : ℝ), S ω) ∂P
  have hJ : DifferentiableAt ℝ J t :=
    differentiableAt_integral_max htR hS.coe_nnreal_real hSb (hSatom t htR) hk
  let G (x : ℝ) :=
    exp (sqrtBoundarySlope a x * (-sqrtBoundary a c x) + sqrtBoundarySlope a x ^ 2 * x / 2) *
      cdf (gaussianReal 0 1)
        ((sqrtBoundary a c x - sqrtBoundarySlope a x * x) / sqrt x)
  have hG : DifferentiableAt ℝ G t := by
    have h₁ : 0 < 1 + t := by linarith
    have hroot : DifferentiableAt ℝ (fun x : ℝ => sqrt (1 + x)) t :=
      ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).sqrt h₁.ne'
    have hb' : DifferentiableAt ℝ (sqrtBoundary a c) t :=
      (hroot.const_mul a).sub_const c
    have hv : DifferentiableAt ℝ (sqrtBoundarySlope a) t :=
      (differentiableAt_const a).div (hroot.const_mul 2)
        (mul_ne_zero (by norm_num) (sqrt_pos.2 h₁).ne')
    have hz := (hb'.sub (hv.mul differentiableAt_id)).div
      (differentiableAt_id.sqrt ht.ne') (sqrt_pos.2 ht).ne'
    have hΦ := (hasDerivAt_stdNormal_cdf _).differentiableAt.comp t hz
    exact (((hv.mul hb'.neg).add
      (((hv.pow 2).mul differentiableAt_id).div_const 2)).exp).mul hΦ
  apply (((hG.sub hJ).const_mul 2).const_add 1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htR.1 htR.2] with x hx
  let u := x.toNNReal
  have hucoe : (u : ℝ) = x := Real.coe_toNNReal _ hx.1.le
  have hu : 0 < u := NNReal.coe_pos.mp (by rw [hucoe]; exact hx.1)
  have huR : u < R := NNReal.coe_lt_coe.mp (by rw [hucoe]; exact hx.2)
  have hkx : Continuous (fun s : ℝ≥0 => k (x, (s : ℝ))) :=
    hk.continuousOn.comp_continuous (continuous_const.prodMk NNReal.continuous_coe)
      (fun s => ⟨show -1 < x by linarith [hx.1], show -1 < (s : ℝ) by linarith [s.coe_nonneg]⟩)
  have hkmax : Continuous (fun s : ℝ≥0 => k (max x (s : ℝ), (s : ℝ))) :=
    hk.continuousOn.comp_continuous ((continuous_const.max NNReal.continuous_coe).prodMk
      NNReal.continuous_coe)
      (fun s => ⟨show -1 < max x (s : ℝ) by linarith [hx.1, le_max_left x (s : ℝ)],
        show -1 < (s : ℝ) by linarith [s.coe_nonneg]⟩)
  have hn (s : ℝ≥0) : 0 ≤ k (max x (s : ℝ), s) := by
    unfold k sqrtBoundaryKernel
    exact mul_nonneg (exp_nonneg _) (cdf_nonneg _ _)
  let m := sqrtBoundarySlope a x
  let φ := tiltedTail m (b u)
  have hφ : Measurable φ := measurable_tiltedTail _ _
  have hgi : ENNReal.ofReal (G x) = ∫⁻ ω, φ (B u ω) ∂P := by
    rw [(hB.hasLaw_eval u).lintegral_comp hφ.aemeasurable]
    have hi := lintegral_tiltedTail m (b u) 0 hu.ne'
    simp only [zero_add, zero_sub, sub_zero, hucoe] at hi
    simpa only [G, φ, b, hucoe, m] using hi.symm
  have hcond := lintegral_endpoint_eq_lintegral_hit hB hm hc hb hb₀ huR.le hφ
    (fun z hz => by simp [φ, tiltedTail, not_lt_of_ge hz])
  have hmix : ENNReal.ofReal (G x) =
      ∫⁻ ω, (Iio u).indicator (fun s => ENNReal.ofReal (k (x, s))) (S ω) ∂P := by
    rw [hgi, hcond, ← lintegral_map ((hkx.measurable.ennreal_ofReal).indicator
      measurableSet_Iio) hS, lintegral_indicator measurableSet_Iio]
    apply setLIntegral_congr_fun measurableSet_Iio
    intro s hs
    have hs' : s < u := hs
    have hsu := NNReal.coe_lt_coe.mpr hs'
    rw [hucoe] at hsu
    change (∫⁻ z : ℝ, tiltedTail m (b u) (b s + z) ∂gaussianReal 0 (u - s)) =
      ENNReal.ofReal (sqrtBoundaryKernel a c (x, s))
    rw [lintegral_tiltedTail m (b u) (b s) (ne_of_gt (tsub_pos_of_lt hs')),
      sqrtBoundaryKernel_eq a c s.coe_nonneg hsu]
    simp only [NNReal.coe_sub hs'.le, hucoe, b, m]
  have hsplit (ω : Ω) :
      ENNReal.ofReal (k (max x (S ω : ℝ), S ω)) =
        (Iio u).indicator (fun s => ENNReal.ofReal (k (x, s))) (S ω) +
          (Ici u).indicator (fun _ => ENNReal.ofReal (1 / 2)) (S ω) := by
    by_cases hlt : S ω < u
    · have hlt' : (S ω : ℝ) < x := by simpa only [hucoe] using NNReal.coe_lt_coe.mpr hlt
      simp [hlt, not_le_of_gt hlt, max_eq_left hlt'.le]
    · have hle' : x ≤ (S ω : ℝ) := by
        simpa only [hucoe] using NNReal.coe_le_coe.mpr (not_lt.mp hlt)
      simp [hlt, not_lt.mp hlt, max_eq_right hle', k, sqrtBoundaryKernel_diag]
  have hJx : J x = G x + (1 / 2) * P.real {ω | u ≤ S ω} := by
    dsimp only [J]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hn (S ω))
      (hkmax.measurable.comp hS).aestronglyMeasurable]
    simp_rw [hsplit]
    have hmeas : Measurable (fun ω =>
        (Iio u).indicator (fun s => ENNReal.ofReal (k (x, s))) (S ω)) :=
      ((hkx.measurable.ennreal_ofReal).indicator measurableSet_Iio).comp hS
    rw [lintegral_add_left hmeas, ← hmix, lintegral_indicator_const_comp hS
      measurableSet_Ici, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ENNReal.toReal_ofReal (show 0 ≤ G x from
        mul_nonneg (exp_nonneg _) (cdf_nonneg _ _))]
    change G x + (1 / 2) * (P {ω | u ≤ S ω}).toReal = _
    rfl
  have hlt_eq : {ω | S ω < u} = {ω | τ ω < (u : WithTop ℝ≥0)} :=
    Set.ext fun ω => truncatedHit_lt_iff huR.le ω
  have hμ : P {ω | τ ω < (u : WithTop ℝ≥0)} = P {ω | τ ω ≤ (u : WithTop ℝ≥0)} := by
    apply measure_congr
    have hne : ∀ᵐ ω ∂P, τ ω ≠ (u : WithTop ℝ≥0) :=
      ae_iff.mpr (by simpa using measure_boundaryHittingTime_eq_zero hB hc hb hb₀ u)
    filter_upwards [hne] with ω hω
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hω⟩
  have hprob : P.real {ω | u ≤ S ω} = 1 - P.real {ω | τ ω ≤ (u : WithTop ℝ≥0)} := by
    have hmeas : MeasurableSet {ω | S ω < u} := hS measurableSet_Iio
    rw [show {ω | u ≤ S ω} = {ω | S ω < u}ᶜ from Set.ext fun ω => not_lt.symm,
      probReal_compl_eq_one_sub hmeas, measureReal_def, hlt_eq, hμ]
    rfl
  change (P {ω | τ ω ≤ (u : WithTop ℝ≥0)}).toReal = 1 + 2 * (G x - J x)
  rw [hJx, hprob, measureReal_def]
  ring

private lemma isBrownianReal_completion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hc : ∀ ω, Continuous (B · ω)) :
    IsBrownianReal (Ω := NullMeasurableSpace Ω P) B P.completion := by
  refine ⟨⟨?_⟩, ae_of_all _ hc⟩
  intro I
  have hl := hB.hasLaw I
  have hm : Measurable (fun ω : NullMeasurableSpace Ω P => I.restrict (B · ω)) :=
    hl.aemeasurable.nullMeasurable.measurable'
  refine ⟨hm.aemeasurable, Measure.ext fun S hS => ?_⟩
  exact (Measure.map_apply hm hS).trans
    (hl.measure_eq (p := (· ∈ S)) hS)

private noncomputable def pathSample (T : ℝ≥0) : ℕ → Icc (0 : ℝ≥0) T :=
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  TopologicalSpace.denseSeq _

private lemma denseRange_pathSample (T : ℝ≥0) : DenseRange (pathSample T) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  exact TopologicalSpace.denseRange_denseSeq _

private lemma ciInf_pathSample {T : ℝ≥0} {f : Icc (0 : ℝ≥0) T → ℝ} (hf : Continuous f) :
    (⨅ n, f (pathSample T n)) = ⨅ s, f s := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have hb := (isCompact_range hf).bddBelow
  have hbn : BddBelow (range (f ∘ pathSample T)) := hb.mono (range_comp_subset_range _ _)
  apply le_antisymm
  · apply le_ciInf
    intro s
    have hclosed : IsClosed {s | (⨅ n, f (pathSample T n)) ≤ f s} :=
      isClosed_le continuous_const hf
    have hsub : range (pathSample T) ⊆ {s | (⨅ n, f (pathSample T n)) ≤ f s} := by
      rintro _ ⟨n, rfl⟩
      exact ciInf_le hbn n
    exact closure_minimal hsub hclosed (denseRange_pathSample T s)
  · exact le_ciInf fun n => ciInf_le hb (pathSample T n)

private abbrev brownianPast {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Ω → Iic T → ℝ :=
  fun ω s => B s ω

private noncomputable def bridgeNoiseSample {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (n : ℕ) : ℝ :=
  B (pathSample T n) ω - ((pathSample T n : ℝ≥0) : ℝ) / T * B T ω

private noncomputable def bridgePositive {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (d e : ℝ) : Set Ω :=
  {ω | 0 < ⨅ n : ℕ, d + ((pathSample T n : ℝ≥0) : ℝ) / T * (e - d) +
    bridgeNoiseSample B T ω n}

private lemma bridgePositive_in_past {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (T : ℝ≥0) (d e : ℝ) :
    MeasurableSet[MeasurableSpace.comap (brownianPast B T) inferInstance]
        (bridgePositive B T d e) := by
  let j (n : ℕ) : Iic T := ⟨pathSample T n, (pathSample T n).2.2⟩
  let v : Iic T := ⟨T, le_rfl⟩
  let S : Set (Iic T → ℝ) := {p | 0 < ⨅ n : ℕ,
    d + ((pathSample T n : ℝ≥0) : ℝ) / T * (e - d) +
      (p (j n) - ((pathSample T n : ℝ≥0) : ℝ) / T * p v)}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_lt measurable_const (Measurable.iInf fun n =>
      measurable_const.add ((measurable_pi_apply (j n)).sub
        ((measurable_pi_apply v).const_mul _)))
  exact ⟨S, hS, rfl⟩

private lemma indepFun_bridgeNoiseSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (bridgeNoiseSample B T) (B T) P := by
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero (P := P)
    (X := fun (n : ℕ) ω => bridgeNoiseSample B T ω n)
    (Y := fun (_ : Unit) ω => B T ω) ?_ ?_ ?_ ?_
  · exact hind.comp measurable_id (measurable_pi_apply ())
  · apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (n | _)
    · let s : ℝ≥0 := pathSample T n
      exact ⟨{s, T},
        { toFun x := x ⟨s, by simp⟩ - (s : ℝ) / T * x ⟨T, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        by simp [bridgeNoiseSample, s]⟩
    · exact ⟨{T},
        { toFun x := x ⟨T, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  · intro n
    exact (hB.aemeasurable _).sub ((hB.aemeasurable T).const_mul _)
  · intro _
    exact hB.aemeasurable T
  · intro n _
    have := hB.isGaussianProcess.isProbabilityMeasure
    have hm s := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    unfold bridgeNoiseSample
    rw [covariance_fun_sub_left (hm _) ((hm T).const_mul _) (hm T),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
      min_eq_left (pathSample T n).2.2, min_self]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (NNReal.coe_pos.mpr hT).ne').symm

private lemma bridgePositive_pointwise {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {T : ℝ≥0} (hc : Continuous (B · ω)) {d e : ℝ}
    (hω : ω ∈ bridgePositive B T d e) (s : Icc (0 : ℝ≥0) T) :
    0 < d + ((s : ℝ≥0) : ℝ) / T * (e - d) + (B s ω - ((s : ℝ≥0) : ℝ) / T * B T ω) := by
  let f (s : Icc (0 : ℝ≥0) T) :=
    d + ((s : ℝ≥0) : ℝ) / T * (e - d) + (B s ω - ((s : ℝ≥0) : ℝ) / T * B T ω)
  have hs : Continuous (fun s : Icc (0 : ℝ≥0) T => (s : ℝ≥0)) := continuous_subtype_val
  have hsc := NNReal.continuous_coe.comp hs
  have hfc : Continuous f :=
    (continuous_const.add ((hsc.div_const _).mul_const _)).add
      ((hc.comp hs).sub ((hsc.div_const _).mul_const _))
  change 0 < ⨅ n : ℕ, f (pathSample T n) at hω
  rw [ciInf_pathSample hfc] at hω
  exact hω.trans_le (ciInf_le (isCompact_range hfc).bddBelow s)

private lemma measureReal_bridgePositive_inter_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    {T : ℝ≥0} (hT : 0 < T) {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    {U : Set ℝ} (hU : MeasurableSet U) :
    P.real (bridgePositive B T d e ∩ B T ⁻¹' U) =
      (1 - exp (-(2 * d * e) / T)) * (gaussianReal 0 T).real U := by
  let S : Set (ℕ → ℝ) := {p | 0 < ⨅ n : ℕ,
    d + ((pathSample T n : ℝ≥0) : ℝ) / T * (e - d) + p n}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_lt measurable_const
      (Measurable.iInf fun n => measurable_const.add (measurable_pi_apply n))
  have hInd := (indepFun_bridgeNoiseSample hB hT).measure_inter_preimage_eq_mul S U hS hU
  change P (bridgePositive B T d e ∩ B T ⁻¹' U) =
    P (bridgePositive B T d e) * P (B T ⁻¹' U) at hInd
  have hEq (ω : Ω) : ω ∈ bridgePositive B T d e ↔
      0 < ⨅ s : Icc (0 : ℝ≥0) T, d + ((s : ℝ≥0) : ℝ) / T * (e - d) +
        1 * B s ω - ((s : ℝ≥0) : ℝ) / T * (1 * B T ω) := by
    let f (s : Icc (0 : ℝ≥0) T) :=
      d + ((s : ℝ≥0) : ℝ) / T * (e - d) + (B s ω - ((s : ℝ≥0) : ℝ) / T * B T ω)
    have hs : Continuous (fun s : Icc (0 : ℝ≥0) T => (s : ℝ≥0)) := continuous_subtype_val
    have hsc := NNReal.continuous_coe.comp hs
    have hfc : Continuous f :=
      (continuous_const.add ((hsc.div_const _).mul_const _)).add
        ((hc ω |>.comp hs).sub ((hsc.div_const _).mul_const _))
    change 0 < (⨅ n, f (pathSample T n)) ↔ _
    rw [ciInf_pathSample hfc]
    simp only [f, one_mul, add_sub_assoc]
  have hevent : (bridgePositive B T d e)ᶜ = {ω |
      (⨅ s : Icc (0 : ℝ≥0) T, d + ((s : ℝ≥0) : ℝ) / T * (e - d) +
        1 * B s ω - ((s : ℝ≥0) : ℝ) / T * (1 * B T ω)) ≤ 0} := by
    ext ω
    simp only [mem_compl_iff, hEq, not_lt, mem_ofPred_eq]
  have hprob := (hB.bridge_barrier_crossing hc).2.2.2.2.2 T hT d e 0 hd he
  simp only [sub_zero] at hprob
  have hmeas : NullMeasurableSet (bridgePositive B T d e) P := by
    change NullMeasurableSet (bridgeNoiseSample B T ⁻¹' S) P
    exact (AEMeasurable.of_eval fun n =>
      (hB.aemeasurable _).sub ((hB.aemeasurable T).const_mul _)).nullMeasurable hS
  have hp : P.real (bridgePositive B T d e) = 1 - exp (-(2 * d * e) / T) := by
    have h := probReal_compl_eq_one_sub₀ hmeas
    rw [hevent, hprob] at h
    linarith
  rw [measureReal_def, hInd, ENNReal.toReal_mul, ← measureReal_def, hp]
  congr 1
  exact (hB.hasLaw_eval T).measureReal_eq hU

private def negativeRestart {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω))
    (r : ℝ≥0) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun s => -(B (r + s) ω - B r ω),
    (((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg⟩

private lemma measurable_negativeRestart {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (B · ω)) (r : ℝ≥0)
    (hm : ∀ s, Measurable (B s)) : Measurable (negativeRestart B hc r) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  exact ((hm (r + s)).sub (hm r)).neg

private lemma map_past_negativeRestart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω)) (r : ℝ≥0) :
    P.map (fun ω => (brownianPast B r ω, negativeRestart B hc r ω)) =
      (P.map (brownianPast B r)).prod (P.map (negativeRestart B hc r)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmp : Measurable (brownianPast B r) := measurable_pi_iff.2 fun s => hm s
  have hmr := measurable_negativeRestart hc r hm
  apply (indepFun_iff_map_prod_eq_prod_map_map hmp.aemeasurable hmr.aemeasurable).1
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A E hA hE
  let w (ω : Ω) (s : ℝ≥0) := B (r + s) ω - B r ω
  have hmr' : Measurable[MeasurableSpace.comap w inferInstance] (negativeRestart B hc r) := by
    let m : MeasurableSpace Ω := MeasurableSpace.comap w inferInstance
    change @Measurable Ω _ m _ (negativeRestart B hc r)
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    change @Measurable Ω ℝ m _ (fun ω => -(w ω s))
    have hw : @Measurable Ω (ℝ≥0 → ℝ) m _ w := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply s).comp hw).neg
  obtain ⟨D, hD, heq⟩ := MeasurableSpace.measurableSet_comap.mp (hmr' hE)
  rw [← heq]
  exact (hB.toIsPreBrownianReal.indepFun_shift r).symm.measure_inter_preimage_eq_mul A D hA hD

private def futureHit (l : ℝ) (t : ℝ≥0) : Set (ℝ × C(ℝ≥0, ℝ)) :=
  {p | ∃ s ≤ t, p.2 s = p.1 - l}

private lemma measurableSet_futureHit (l : ℝ) (t : ℝ≥0) : MeasurableSet (futureHit l t) := by
  let X (s : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) := p.2 s - (p.1 - l)
  have hm (s : ℝ≥0) : Measurable (X s) :=
    ((ContinuousMap.measurable_eval s).comp measurable_snd).sub (measurable_fst.sub_const l)
  have hc (p : ℝ × C(ℝ≥0, ℝ)) : Continuous (X · p) := p.2.continuous.sub continuous_const
  have hs := boundaryHittingTime_isStoppingTime continuous_const hm hc
    (b := fun _ => 0)
  have heq : futureHit l t = {p | boundaryHittingTime (fun _ => 0) X p ≤
      (t : WithTop ℝ≥0)} := by
    ext p
    change (∃ s ≤ t, p.2 s = p.1 - l) ↔
      hittingAfter (fun s p => X s p - 0) {0} 0 p ≤ (t : WithTop ℝ≥0)
    simp only [sub_zero]
    rw [hittingAfter_zero_le_iff (hc p)]
    simp [X, sub_eq_zero]
  rw [heq]
  exact hs.measurable' measurableSet_Iic

private lemma measure_futureHit_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hm : ∀ s, Measurable (W s)) (hc : ∀ ω, Continuous (W · ω))
    {l y : ℝ} (hy : l < y) {r v : ℝ≥0} (hr : 0 < r) (hrv : r ≤ v) :
    P.real {ω | (∃ s ≤ v, W s ω = y - l) ∧ ¬∃ s ≤ r, W s ω = y - l} =
      ∫ s in (r : ℝ)..(v : ℝ),
        (y - l) / sqrt (2 * π * s ^ 3) * exp (-((y - l) ^ 2) / (2 * s)) := by
  let A (t : ℝ≥0) : Set Ω := {ω | ∃ s ≤ t, W s ω = y - l}
  have hmA (t : ℝ≥0) : MeasurableSet (A t) := by
    let f (ω : Ω) : ℝ × C(ℝ≥0, ℝ) := (y, ⟨fun s => W s ω, hc ω⟩)
    have hf : Measurable f := measurable_const.prodMk (ContinuousMap.measurable_iff_eval.2 hm)
    exact hf (measurableSet_futureHit l t)
  let p (s : ℝ) := (y - l) / sqrt (2 * π * s ^ 3) * exp (-((y - l) ^ 2) / (2 * s))
  have hmass (t : ℝ≥0) : P.real (A t) = ∫ s in (0 : ℝ)..(t : ℝ), p s := by
    have hh := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.measure_hitting_le
      hW hc (sub_pos.mpr hy) t
    have hA : A t = {ω | ∃ s ∈ Icc (0 : ℝ≥0) t, W s ω = y - l} := by
      ext ω
      simp [A]
    rw [measureReal_def, hA, hh, ENNReal.toReal_ofReal]
    apply intervalIntegral.integral_nonneg (NNReal.coe_nonneg _)
    intro s hs
    have hs₀ := hs.1
    positivity
  have hsubset : A r ⊆ A v := fun _ ⟨s, hs, he⟩ => ⟨s, hs.trans hrv, he⟩
  change P.real (A v \ A r) = _
  rw [measureReal_sdiff hsubset (hmA r), hmass v, hmass r]
  have hInt0r : IntervalIntegrable p volume 0 (r : ℝ) := by
    by_contra hbad
    have hg : 0 < (gaussianReal 0 r).real (Ioi (y - l)) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
      have hmono := strictMono_cdf_gaussianReal 0 hr.ne'
        (show y - l < y - l + 1 by linarith)
      linarith [cdf_le_one (gaussianReal 0 r) (y - l + 1)]
    have ht : P.real {ω | y - l < W r ω} =
        (gaussianReal 0 r).real (Ioi (y - l)) :=
      (hW.hasLaw_eval r).measureReal_eq measurableSet_Ioi
    have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | y - l < W r ω} → ω ∈ A r := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω hlt
      have hm' : y - l ∈ Icc (W 0 ω) (W r ω) := ⟨by rw [hω]; linarith, hlt.le⟩
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le (hc ω).continuousOn hm'
      exact ⟨s, hs.2, he⟩
    have hpos : 0 < P.real (A r) := (ht.symm ▸ hg).trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
    rw [hmass r, intervalIntegral.integral_undef hbad] at hpos
    exact (lt_irrefl 0 hpos)
  have hIntRv : IntervalIntegrable p volume (r : ℝ) (v : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (NNReal.coe_le_coe.mpr hrv)]
    have hp : ∀ s ∈ Icc (r : ℝ) (v : ℝ), 0 < s :=
      fun s hs => (NNReal.coe_pos.mpr hr).trans_le hs.1
    unfold p
    apply ContinuousOn.mul
    · exact continuousOn_const.div (by fun_prop) (fun s hs => by
        have := hp s hs
        positivity)
    · apply continuous_exp.continuousOn.comp
        (continuousOn_const.div (by fun_prop) (fun s hs => by
          have := hp s hs
          positivity))
      exact mapsTo_univ _ _
  linarith [intervalIntegral.integral_add_adjacent_intervals hInt0r hIntRv]

private lemma measureReal_hitWindow_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω))
    {b : ℝ≥0 → ℝ} (hb : Continuous b) (hbmono : Monotone b) {r h : ℝ≥0}
    (hr : 0 < r) {d z : ℝ} (hd : 0 < d) (hz : b (r + r) ≤ z)
    (hbline : ∀ s ≤ r, b s ≤ -d + (s : ℝ) / r * (z + d))
    {L : ℝ} (hL : 0 ≤ L)
    (hfuture : ∀ y ∈ Icc (z + 1) (z + 2),
      L ≤ ∫ s in (r : ℝ)..((r + h : ℝ≥0) : ℝ),
        (y - b (r + r)) / sqrt (2 * π * s ^ 3) *
          exp (-((y - b (r + r)) ^ 2) / (2 * s))) :
    (1 - exp (-(2 * d) / r)) * (gaussianReal 0 r).real (Icc (z + 1) (z + 2)) * L ≤
      P.real {ω | (r + r : ℝ≥0) < boundaryHittingTime b B ω ∧
        boundaryHittingTime b B ω ≤ ((r + r + h : ℝ≥0) : WithTop ℝ≥0)} := by
  let l := b (r + r)
  let U := Icc (z + 1) (z + 2)
  let X := brownianPast B r
  let W := negativeRestart B hc r
  let j : Iic r := ⟨r, le_rfl⟩
  let D := futureHit l (r + h) \ futureHit l r
  have hD : MeasurableSet D :=
    (measurableSet_futureHit _ _).diff (measurableSet_futureHit _ _)
  have hmp : Measurable X := measurable_pi_iff.2 fun s => hm s
  have hmw := measurable_negativeRestart hc r hm
  let Z (s : ℝ≥0) (ω : Ω) := W ω s
  have hZ : IsBrownianReal Z P :=
    ⟨(hB.toIsPreBrownianReal.shift r).neg, ae_of_all _ fun ω => (W ω).continuous⟩
  obtain ⟨A₀, hA₀, heq⟩ := bridgePositive_in_past (B := B) r d 1
  let A := A₀ ∩ (fun p : Iic r → ℝ => p j) ⁻¹' U
  have hA : MeasurableSet A := hA₀.inter ((measurable_pi_apply j) measurableSet_Icc)
  have hAX : X ⁻¹' A = bridgePositive B r d 1 ∩ B r ⁻¹' U := by
    rw [← heq]
    rfl
  let E : Set ((Iic r → ℝ) × C(ℝ≥0, ℝ)) :=
    (Prod.fst ⁻¹' A) ∩ (fun p => (p.1 j, p.2)) ⁻¹' D
  have hE : MeasurableSet E := (measurable_fst hA).inter
    ((((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd) hD)
  have hmass : (P.map X).prod (P.map W) E =
      ∫⁻ p in A, (P.map W) ((fun f => (p j, f)) ⁻¹' D) ∂P.map X := by
    rw [Measure.prod_apply hE, ← lintegral_indicator hA]
    apply lintegral_congr
    intro p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]
      congr 1
      ext f
      simp [E, hp]
    · rw [indicator_of_notMem hp]
      have hemp : Prod.mk p ⁻¹' E = ∅ := by
        ext f
        simp [E, hp]
      rw [hemp, measure_empty]
  have hlower (p : Iic r → ℝ) (hp : p ∈ A) :
      ENNReal.ofReal L ≤ (P.map W) ((fun f => (p j, f)) ⁻¹' D) := by
    have hyU : p j ∈ U := hp.2
    have hy : l < p j := lt_of_le_of_lt hz (by linarith [hyU.1])
    have hsec : MeasurableSet ((fun f => (p j, f)) ⁻¹' D) :=
      (measurable_const.prodMk measurable_id) hD
    rw [Measure.map_apply hmw hsec, ← ofReal_measureReal (μ := P)]
    apply ENNReal.ofReal_le_ofReal
    change L ≤ P.real {ω | (∃ s ≤ r + h, Z s ω = p j - l) ∧
      ¬∃ s ≤ r, Z s ω = p j - l}
    rw [measure_futureHit_interval hZ (fun s => (ContinuousMap.measurable_eval s).comp hmw)
      (fun ω => (W ω).continuous) hy hr le_self_add]
    exact hfuture _ hyU
  have hlowMass : ENNReal.ofReal L * P (X ⁻¹' A) ≤
      P ((fun ω => (X ω, W ω)) ⁻¹' E) := by
    rw [← Measure.map_apply (hmp.prodMk hmw) hE,
      map_past_negativeRestart hB hm hc r, hmass, ← Measure.map_apply hmp hA]
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' hA).2 (ae_of_all _ hlower))
  have hsub : ∀ᵐ ω ∂P, ω ∈ (fun ω => (X ω, W ω)) ⁻¹' E →
      ω ∈ {ω | (r + r : ℝ≥0) < boundaryHittingTime b B ω ∧
        boundaryHittingTime b B ω ≤ ((r + r + h : ℝ≥0) : WithTop ℝ≥0)} := by
    refine ae_of_all _ fun ω hω => ?_
    have hXA : ω ∈ X ⁻¹' A := hω.1
    rw [hAX] at hXA
    have hyU : B r ω ∈ U := hXA.2
    have hy : l < B r ω := lt_of_le_of_lt hz (by linarith [hyU.1])
    have hW₀ : Z 0 ω = 0 := by simp [Z, W, negativeRestart]
    have hhit : (∃ s ≤ r + h, Z s ω = B r ω - l) ∧
        ¬∃ s ≤ r, Z s ω = B r ω - l := hω.2
    have hfirst (s : ℝ≥0) (hs : s ≤ r) : b s < B s ω := by
      have hbridge := bridgePositive_pointwise (hc ω) hXA.1 ⟨s, zero_le, hs⟩
      change 0 < d + (s : ℝ) / r * (1 - d) + (B s ω - (s : ℝ) / r * B r ω) at hbridge
      have hm' := mul_le_mul_of_nonneg_left hyU.1
        (show 0 ≤ (s : ℝ) / r by positivity)
      linarith [hbline s hs]
    have hpost (u : ℝ≥0) (hu : u ≤ r) : Z u ω < B r ω - l := by
      by_contra! hn
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc zero_le (W ω).continuous.continuousOn
        (show B r ω - l ∈ Icc (Z 0 ω) (Z u ω) from
          ⟨by rw [hW₀]; linarith, hn⟩)
      exact hhit.2 ⟨v, hv.2.trans hu, he⟩
    have hsurvive (s : ℝ≥0) (hs : s ≤ r + r) : b s < B s ω := by
      by_cases hs' : s ≤ r
      · exact hfirst s hs'
      · have hrs : r ≤ s := le_of_not_ge hs'
        have hts : s - r ≤ r := (tsub_le_iff_right).2 hs
        have hx := hpost (s - r) hts
        change -(B (r + (s - r)) ω - B r ω) < B r ω - l at hx
        rw [add_tsub_cancel_of_le hrs] at hx
        exact (hbmono hs).trans_lt (by linarith)
    have hcont : Continuous (fun s => B s ω - b s) := (hc ω).sub hb
    have hnot : ¬boundaryHittingTime b B ω ≤ ((r + r : ℝ≥0) : WithTop ℝ≥0) := by
      intro h
      obtain ⟨s, hs, he⟩ := (hittingAfter_zero_le_iff
        (X := fun s ω => B s ω - b s) hcont 0 _).mp h
      exact (sub_pos.mpr (hsurvive s hs)).ne' he
    obtain ⟨s, hs, he⟩ := hhit.1
    have hsr : r < s := lt_of_not_ge (fun h => hhit.2 ⟨s, h, he⟩)
    have hBx : B (r + s) ω = l := by
      change -(B (r + s) ω - B r ω) = B r ω - l at he
      linarith
    obtain ⟨v, hv, hval⟩ := intermediate_value_Icc' zero_le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (B (r + s) ω - b (r + s)) (B 0 ω - b 0) from
        ⟨by rw [hBx]; exact sub_nonpos.mpr (hbmono (add_le_add_right hsr.le r)),
          sub_nonneg.mpr (hfirst 0 zero_le).le⟩)
    refine ⟨lt_of_not_ge hnot, ?_⟩
    apply (hittingAfter_zero_le_iff (X := fun s ω => B s ω - b s) hcont 0 _).2
    exact ⟨v, hv.2.trans (by simpa only [add_assoc] using add_le_add_right hs r), hval⟩
  have hrMass := ENNReal.toReal_mono (measure_ne_top P _)
    (hlowMass.trans (measure_mono_ae hsub))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, hAX, ← measureReal_def,
    measureReal_bridgePositive_inter_endpoint hB hc hr hd one_pos measurableSet_Icc,
    mul_one, mul_comm L] at hrMass
  exact hrMass

private lemma square_div_bound {a t y : ℝ} (ht : 8 ≤ t)
    (hy₀ : 0 ≤ y) (hy : y ≤ a * t / 4 + 2) :
    y ^ 2 / t ≤ a ^ 2 * t / 8 + 1 := by
  have htp : 0 < t := by linarith
  have h₁ : y ^ 2 ≤ (a * t / 4 + 2) ^ 2 := by gcongr
  have h₂ : (a * t / 4 + 2) ^ 2 ≤ a ^ 2 * t ^ 2 / 8 + 8 := by
    nlinarith [sq_nonneg (a * t / 4 - 2)]
  apply (div_le_iff₀ htp).2
  calc
    _ ≤ a ^ 2 * t ^ 2 / 8 + 8 := h₁.trans h₂
    _ ≤ _ := by nlinarith

private lemma gaussian_band_lower {a t z : ℝ} (ht : 8 ≤ t)
    {r : ℝ≥0} (hr : 0 < r) (hrt : 2 * (r : ℝ) = t)
    (hz₀ : 0 ≤ z) (hz : z ≤ a * t / 4) :
    exp (-a ^ 2 * t / 8 - 1) / (2 * t) ≤
      (gaussianReal 0 r).real (Icc (z + 1) (z + 2)) := by
  have htp : 0 < t := by linarith
  have hnorm : sqrt (2 * π * (r : ℝ)) ≤ 2 * t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [show 2 * π * (r : ℝ) = π * t by rw [← hrt]; ring]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le htp.le,
      mul_nonneg htp.le (show 0 ≤ t - 1 by linarith)]
  have hroot : 0 < sqrt (2 * π * (r : ℝ)) := by positivity
  let C := exp (-a ^ 2 * t / 8 - 1) / (2 * t)
  have hpoint (y : ℝ) (hy : y ∈ Icc (z + 1) (z + 2)) : C ≤ gaussianPDFReal 0 r y := by
    have hsq := square_div_bound (y := y) ht (by linarith [hy.1])
      (show y ≤ a * t / 4 + 2 by linarith [hy.2, hz])
    rw [gaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hrt]
    unfold C
    rw [div_eq_inv_mul]
    apply mul_le_mul (inv_le_inv₀ (by positivity) hroot |>.mpr hnorm)
      (Real.exp_le_exp.mpr (by
        rw [neg_div]
        simpa only [neg_add, sub_eq_add_neg, neg_div, neg_mul] using neg_le_neg hsq))
      (exp_nonneg _) (by positivity)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hr.ne',
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun y _ => gaussianPDFReal_nonneg _ _ _))]
  have h := setIntegral_mono_on (f := fun _ : ℝ => C) (integrableOn_const (by simp))
    (integrable_gaussianPDFReal 0 r).integrableOn measurableSet_Icc hpoint
  simpa [volume_Icc, show z + 2 - (z + 1) = 1 by ring, C] using h

private lemma constant_hit_density_lower {a t y l : ℝ} (ht : 8 ≤ t)
    (hy₀ : 1 ≤ y - l) (hy : y - l ≤ a * t / 4 + 2) {s : ℝ}
    (hs : t / 2 ≤ s) (hst : s ≤ t) :
    exp (-a ^ 2 * t / 8 - 1) / (2 * t ^ 2) ≤
      (y - l) / sqrt (2 * π * s ^ 3) * exp (-((y - l) ^ 2) / (2 * s)) := by
  have htp : 0 < t := by linarith
  have hsp : 0 < s := by linarith
  have hroot : 0 < sqrt (2 * π * s ^ 3) := by positivity
  have hnorm : sqrt (2 * π * s ^ 3) ≤ 2 * t ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ : 2 * π * s ^ 3 ≤ 8 * t ^ 3 := by
      gcongr
      linarith [Real.pi_lt_four]
    have h2 : 0 ≤ t - 2 := by linarith
    exact h₁.trans (by nlinarith [mul_nonneg (pow_nonneg htp.le 3) h2])
  have hsq : (y - l) ^ 2 / (2 * s) ≤ a ^ 2 * t / 8 + 1 :=
    (div_le_div_of_nonneg_left (sq_nonneg _) htp (by linarith)).trans
      (square_div_bound ht (by linarith) hy)
  rw [div_eq_inv_mul]
  apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (exp_nonneg _) (by positivity)
  swap
  · rw [neg_div]
    simpa only [neg_add, sub_eq_add_neg, neg_div, neg_mul] using neg_le_neg hsq
  calc
    _ ≤ (sqrt (2 * π * s ^ 3))⁻¹ := (inv_le_inv₀ (by positivity) hroot).mpr hnorm
    _ = 1 / sqrt (2 * π * s ^ 3) := by rw [one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hy₀ hroot.le

private lemma bridge_survival_lower {a t d : ℝ} (ha : 0 < a) (ht : 8 ≤ t)
    (hat : 16 ≤ a ^ 2 * t) (hd : 0 < d) (hdt : d ≤ a * t / 4) :
    (d / a) / t ^ 2 ≤ 1 - exp (-(4 * d / t)) := by
  have htp : 0 < t := by linarith
  have hat₁ : 1 ≤ a * t := by
    have hsq : 16 * t ≤ (a * t) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hat htp.le]
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a * t by positivity) (show 0 ≤ 1 - a * t by linarith)]
  let v := 4 * d / t
  have hv : 0 < v := by positivity
  have hE : exp (-v) ≤ 1 / (1 + v) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ exp (-v) * exp v := mul_le_mul_of_nonneg_left
        (by simpa only [add_comm 1 v] using Real.add_one_le_exp v) (exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
  have hsmall : (d / a) / t ^ 2 ≤ v / (1 + v) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    unfold v
    have haux : t + 4 * d ≤ 4 * a * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hat₁ htp.le,
        mul_nonneg (show 0 ≤ a * t by positivity) (show 0 ≤ t - 1 by linarith)]
    have := mul_le_mul_of_nonneg_left haux hd.le
    field_simp
    nlinarith
  have hs : v / (1 + v) = 1 - 1 / (1 + v) := by field_simp; ring
  rw [hs] at hsmall
  exact hsmall.trans (sub_le_sub_left hE 1)

private lemma sqrtBoundary_interval_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s))
    (hc : ∀ ω, Continuous (B · ω)) {a c : ℝ} (ha : 0 < a) (hac : a < c)
    {T h : ℝ≥0} (hT : 8 ≤ (T : ℝ)) (haT : 16 ≤ a ^ 2 * T)
    (hcT : (c / a) ^ 2 ≤ 1 + T) (hh : h ≤ 1) :
    ((c - a) / a) / (4 * (T : ℝ) ^ 5) * exp (-a ^ 2 * T / 4 - 2) * (h : ℝ) ≤
      P.real {ω | (T : WithTop ℝ≥0) <
        boundaryHittingTime (fun s => sqrtBoundary a c s) B ω ∧
        boundaryHittingTime (fun s => sqrtBoundary a c s) B ω ≤
          ((T + h : ℝ≥0) : WithTop ℝ≥0)} := by
  let t : ℝ := T
  have ht : 8 ≤ t := hT
  have htp : 0 < t := by linarith
  let r : ℝ≥0 := T / 2
  have hr : 0 < r := div_pos (NNReal.coe_pos.1 htp) (by norm_num)
  have hrT : r + r = T := by dsimp [r]; ring
  have hrt : 2 * (r : ℝ) = t := by
    have hh' := congrArg NNReal.toReal hrT
    change (↑(r + r) : ℝ) = t at hh'
    rw [NNReal.coe_add] at hh'
    linarith
  let d := c - a
  have hd : 0 < d := sub_pos.mpr hac
  let z := a * t / 4 - d
  let b : ℝ≥0 → ℝ := fun s => sqrtBoundary a c s
  have hb : Continuous b := by unfold b sqrtBoundary; fun_prop
  have hbmono : Monotone b := by
    intro s u hsu
    unfold b sqrtBoundary
    gcongr
  have hroot : sqrt (1 + t) ≤ 1 + t / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg htp.le (show 0 ≤ t - 8 by linarith)]
  have hcroot : c / a ≤ sqrt (1 + t) := by
    have hc : 0 < c := ha.trans hac
    apply (Real.le_sqrt (div_nonneg hc.le ha.le) (by positivity)).2
    exact hcT
  have hb₀ : 0 ≤ b (r + r) := by
    unfold b sqrtBoundary
    rw [hrT]
    linarith [(div_le_iff₀ ha).1 hcroot]
  have hz : b (r + r) ≤ z := by
    unfold b sqrtBoundary z d
    rw [hrT]
    linarith [mul_le_mul_of_nonneg_left hroot ha.le]
  have hline (s : ℝ≥0) (_ : s ≤ r) : b s ≤ -d + (s : ℝ) / r * (z + d) := by
    have hsroot : sqrt (1 + (s : ℝ)) ≤ 1 + (s : ℝ) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (s : ℝ)]
    have hline' : (s : ℝ) / r * (z + d) = a * s / 2 := by
      have he : z + d = a * r / 2 := by dsimp [z]; linarith [congrArg (a * ·) hrt]
      rw [he]
      field_simp [(NNReal.coe_pos.mpr hr).ne']
    rw [hline']
    unfold b sqrtBoundary d
    linarith [mul_le_mul_of_nonneg_left hsroot ha.le]
  let C := exp (-a ^ 2 * t / 8 - 1)
  let L := C / (2 * t ^ 2) * (h : ℝ)
  have hL : 0 ≤ L := by unfold L C; positivity
  have hfuture (y : ℝ) (hy : y ∈ Icc (z + 1) (z + 2)) :
      L ≤ ∫ s in (r : ℝ)..((r + h : ℝ≥0) : ℝ),
        (y - b (r + r)) / sqrt (2 * π * s ^ 3) *
          exp (-((y - b (r + r)) ^ 2) / (2 * s)) := by
    have hrv : (r : ℝ) ≤ ((r + h : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add (a := r) (b := h)
    let f (s : ℝ) := (y - b (r + r)) / sqrt (2 * π * s ^ 3) *
      exp (-((y - b (r + r)) ^ 2) / (2 * s))
    have hf : IntervalIntegrable f volume (r : ℝ) ((r + h : ℝ≥0) : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hrv]
      unfold f
      have hs (s : ℝ) (hs : s ∈ Icc (r : ℝ) ((r + h : ℝ≥0) : ℝ)) : 0 < s :=
        (NNReal.coe_pos.mpr hr).trans_le hs.1
      exact (continuousOn_const.div (by fun_prop) (fun s h => by have := hs s h; positivity)).mul
        (continuous_exp.continuousOn.comp
          (continuousOn_const.div (by fun_prop) (fun s h => by have := hs s h; positivity))
          (mapsTo_univ _ _))
    have hm := intervalIntegral.integral_mono_on hrv
      (intervalIntegrable_const (c := C / (2 * t ^ 2))) hf (fun s hs => by
        have hsr : t / 2 ≤ s := by linarith [hs.1]
        have hsT : s ≤ t := by
          have hh₁ : (h : ℝ) ≤ 1 := by exact_mod_cast hh
          have hs' := hs.2
          rw [NNReal.coe_add] at hs'
          linarith
        exact constant_hit_density_lower ht (by linarith [hy.1, hz])
          (by dsimp [z] at hy; linarith [hy.2, hd, hb₀]) hsr hsT)
    rw [intervalIntegral.integral_const, NNReal.coe_add, add_sub_cancel_left, smul_eq_mul] at hm
    simpa only [L, NNReal.coe_add, mul_comm (h : ℝ)] using hm
  have hmass := measureReal_hitWindow_lower hB hm hc hb hbmono hr hd hz hline hL hfuture
  have hfirst : (d / a) / t ^ 2 ≤ 1 - exp (-(2 * d) / r) := by
    rw [show -(2 * d) / r = -(4 * d / t) by
      have he : (r : ℝ) = t / 2 := by linarith
      rw [he]
      ring]
    exact bridge_survival_lower ha ht haT hd (by dsimp [z] at hz; linarith)
  have hband := gaussian_band_lower ht hr hrt (hb₀.trans hz)
    (show z ≤ a * t / 4 by dsimp [z]; linarith)
  have hlb := mul_le_mul_of_nonneg_right
    (mul_le_mul hfirst hband (by positivity)
      (le_trans (by positivity : 0 ≤ (d / a) / t ^ 2) hfirst)) hL
  rw [hrT] at hmass
  refine le_trans ?_ (hlb.trans hmass)
  change (d / a) / (4 * t ^ 5) * exp (-a ^ 2 * t / 4 - 2) * (h : ℝ) ≤
    (d / a) / t ^ 2 * (C / (2 * t)) * L
  apply le_of_eq
  unfold C L
  rw [show -a ^ 2 * t / 4 - 2 = (-a ^ 2 * t / 8 - 1) + (-a ^ 2 * t / 8 - 1) by ring,
    exp_add]
  ring

private lemma sqrtBoundary_density_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous (B · ω))
    {a c : ℝ} (ha : 0 < a) (hac : a < c) {t g : ℝ}
    (ht : 8 ≤ t) (hat : 16 ≤ a ^ 2 * t) (hct : (c / a) ^ 2 ≤ 1 + t)
    (hg : HasDerivAt (fun x : ℝ => (P {ω |
      boundaryHittingTime (fun s => sqrtBoundary a c s) B ω ≤
        (x.toNNReal : WithTop ℝ≥0)}).toReal) g t) :
    ((c - a) / a) / (4 * t ^ 5) * exp (-a ^ 2 * t / 4 - 2) ≤ g := by
  let b : ℝ≥0 → ℝ := fun s => sqrtBoundary a c s
  have hb : Continuous b := by unfold b sqrtBoundary; fun_prop
  let τ := boundaryHittingTime b B
  have hτ := boundaryHittingTime_isStoppingTime hb hm hc
  let T := t.toNNReal
  have ht₀ : 0 ≤ t := by linarith
  have hT : (T : ℝ) = t := Real.coe_toNNReal _ ht₀
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  have hnhds : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hnhds, self_mem_nhdsWithin] with v hv₁ hv₀
  change 0 < v at hv₀
  let V := v.toNNReal
  have hV : (V : ℝ) = v := Real.coe_toNNReal _ hv₀.le
  have hTV : T + V = (t + v).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, hT, hV, Real.coe_toNNReal _ (by linarith)]
  have hvle : V ≤ 1 := NNReal.coe_le_coe.mp (by rw [hV, NNReal.coe_one]; exact hv₁.le)
  have hw := sqrtBoundary_interval_lower hB hm hc ha hac
    (T := T) (h := V) (by rwa [hT]) (by rwa [hT]) (by rwa [hT]) hvle
  rw [hT, hV, hTV] at hw
  let A := {ω | τ ω ≤ (T : WithTop ℝ≥0)}
  let D := {ω | τ ω ≤ ((t + v).toNNReal : WithTop ℝ≥0)}
  have hA : MeasurableSet A := hτ.measurable' measurableSet_Iic
  have hsub : A ⊆ D := fun _ h =>
    h.trans (WithTop.coe_le_coe.2 (Real.toNNReal_mono (by linarith)))
  have hdiff : P.real (D \ A) = P.real D - P.real A := measureReal_sdiff hsub hA
  have hwin : {ω | (T : WithTop ℝ≥0) < τ ω ∧
      τ ω ≤ ((t + v).toNNReal : WithTop ℝ≥0)} = D \ A := by
    ext ω
    simp only [A, D, mem_ofPred_eq, Set.mem_sdiff, not_le]
    tauto
  rw [hwin, hdiff] at hw
  change _ ≤ v⁻¹ * (P.real D - P.real A)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hv₀).2 hw

private lemma compare_density_bounds {a t d : ℝ} (ht : 8 ≤ t)
    (hat : 16 ≤ a ^ 2 * t) (hd : 0 ≤ d) :
    (512 / (9 * π) * d) / t ^ 6 * exp (-(a ^ 2 / 64) * t ^ 3) ≤
      d / (4 * t ^ 5) * exp (-a ^ 2 * t / 4 - 2) := by
  have htp : 0 < t := by linarith
  have h₁ : 512 / (9 * π) ≤ (20 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_gt_three]
  have hcoef : (512 / (9 * π) * d) / t ^ 6 ≤ (d / (4 * t ^ 5)) * 10 := by
    have hc : 512 / (9 * π) ≤ (10 / 4) * t := h₁.trans (by linarith)
    apply (div_le_iff₀ (by positivity : 0 < t ^ 6)).2
    have he : d / (4 * t ^ 5) * 10 * t ^ 6 = (10 / 4) * t * d := by
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right hc hd
  have hgap : 10 + (-(a ^ 2 / 64) * t ^ 3) ≤ -a ^ 2 * t / 4 - 2 := by
    have hs : 64 ≤ t ^ 2 := by nlinarith
    have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ a ^ 2 * t by positivity)
    nlinarith
  have hE : 10 * exp (-(a ^ 2 / 64) * t ^ 3) ≤ exp (-a ^ 2 * t / 4 - 2) := by
    calc
      _ ≤ exp 10 * exp (-(a ^ 2 / 64) * t ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (10 : ℝ)]) (exp_nonneg _)
      _ ≤ _ := by rw [← exp_add]; exact Real.exp_le_exp.mpr hgap
  calc
    _ ≤ (d / (4 * t ^ 5) * 10) * exp (-(a ^ 2 / 64) * t ^ 3) :=
      mul_le_mul_of_nonneg_right hcoef (exp_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hE (by positivity)

private lemma exp_time_eq_sqrt {β : ℝ} (hβ : 0 < β) (s : ℝ≥0) :
    exp (β * ouTime β s) = sqrt (1 + s) := by
  rw [← Real.sqrt_sq (Real.exp_nonneg _), ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * (β * (ouTime β s : ℝ)) = 2 * β * ouTime β s by ring, exp_ouTime hβ]

private lemma firstPassageTime_le_iff {Ω : Type*} {β σ x₀ θ : ℝ}
    {Y : ℝ≥0 → Ω → ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hcont : ∀ ω, Continuous (Y · ω)) (ω : Ω) (t : ℝ≥0) :
    firstPassageTime β x₀ θ Y ω ≤ (t : WithTop ℝ≥0) ↔
      boundaryHittingTime (boundary β σ x₀ θ) (brownianOfOU β σ Y) ω ≤
        (brownianClock β t : WithTop ℝ≥0) := by
  have hX : Continuous (fun s : ℝ≥0 => x₀ * exp (-β * s) + Y s ω) :=
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).add
      (hcont ω)
  have hb : Continuous (boundary β σ x₀ θ) := by unfold boundary; fun_prop
  have hcross (s : ℝ≥0) :
      x₀ * exp (-β * ouTime β s) + Y (ouTime β s) ω = θ ↔
        brownianOfOU β σ Y s ω - boundary β σ x₀ θ s = 0 := by
    unfold brownianOfOU boundary
    have hfactor : sqrt (2 * β) / σ ≠ 0 := by positivity
    have heprod : exp (β * ouTime β s) * exp (-β * ouTime β s) = 1 := by
      rw [← Real.exp_add, show β * ouTime β s + -β * ouTime β s = 0 by ring, Real.exp_zero]
    rw [show sqrt (1 + (s : ℝ)) = exp (β * ouTime β s) from (exp_time_eq_sqrt hβ s).symm,
      ← sub_eq_zero (b := θ), show
        sqrt (2 * β) / σ * exp (β * ouTime β s) * Y (ouTime β s) ω -
          sqrt (2 * β) / σ * (θ * exp (β * ouTime β s) - x₀) =
        (sqrt (2 * β) / σ * exp (β * ouTime β s)) *
          (x₀ * exp (-β * ouTime β s) + Y (ouTime β s) ω - θ) by
            linear_combination -(sqrt (2 * β) / σ * x₀) * heprod]
    rw [mul_eq_zero, or_iff_right_of_imp (False.elim ∘
      mul_ne_zero hfactor (Real.exp_ne_zero _))]
  rw [firstPassageTime, boundaryHittingTime, hittingAfter_zero_le_iff hX]
  have hdiff : Continuous (fun s : ℝ≥0 => brownianOfOU β σ Y s ω - boundary β σ x₀ θ s) :=
    (brownianOfOU_continuous hcont ω).sub hb
  rw [hittingAfter_zero_le_iff (X := fun s ω => brownianOfOU β σ Y s ω - boundary β σ x₀ θ s)
    hdiff]
  constructor
  · rintro ⟨s, hst, hs⟩
    exact ⟨brownianClock β s, brownianClock_monotone β hβ hst,
      (hcross _).mp (by simpa only [ouTime_brownianClock hβ] using hs)⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨ouTime β s, (ouTime_monotone β hβ hs).trans_eq (ouTime_brownianClock hβ t),
      (hcross _).mpr he⟩

private lemma brownianClock_toNNReal (β t : ℝ) (ht : 0 ≤ t) :
    brownianClock β t.toNNReal = (exp (2 * β * t) - 1).toNNReal := by
  unfold brownianClock
  rw [Real.coe_toNNReal _ ht]

private lemma cutoff_lt_of_time_lt {β M t : ℝ} (hβ : 0 < β) (hM : 8 ≤ M)
    (ht : log (1 + M) / (2 * β) < t) : M < exp (2 * β * t) - 1 := by
  have h₁ : 0 < 1 + M := by linarith
  have h₂ : log (1 + M) < 2 * β * t := by
    rw [mul_comm (2 * β)]
    exact (div_lt_iff₀ (by positivity)).1 ht
  linarith [Real.exp_lt_exp.mpr h₂, Real.exp_log h₁]

private lemma exp_absorbs_polynomial {s H : ℝ} (hs : 8 < s) (hH : 0 ≤ H) :
    exp (-(1 + H) * (s + 1) ^ 3) < (s ^ 6)⁻¹ * exp (-H * s ^ 3) := by
  have hs₀ : 0 < s := by linarith
  have hlog : 6 * log s < (s + 1) ^ 3 := by
    have hcube : 6 * s < (s + 1) ^ 3 := by
      nlinarith [mul_pos (show 0 < s - 2 by linarith) (sq_pos_of_pos hs₀)]
    linarith [Real.log_le_sub_one_of_pos hs₀]
  have hpow : s ^ 3 ≤ (s + 1) ^ 3 := by gcongr; linarith
  have hinv : (s ^ 6)⁻¹ = exp (-(6 * log s)) := by
    rw [Real.exp_neg, show 6 * log s = (6 : ℕ) * log s by norm_num,
      Real.exp_nat_mul, Real.exp_log hs₀]
  rw [hinv, ← Real.exp_add, Real.exp_lt_exp]
  nlinarith [mul_nonneg hH (sub_nonneg.mpr hpow)]

private lemma density_bound_timeChange {β K H M : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hH : 0 ≤ H) (hM : 8 ≤ M) {g : ℝ → ℝ}
    (hg : ∀ s, M < s → K / s ^ 6 * exp (-H * s ^ 3) ≤ g s)
    {t : ℝ} (ht : log (1 + M) / (2 * β) < t) :
    2 * β * K * exp (-(1 + H) * exp (6 * β * t)) <
      (2 * β * exp (2 * β * t)) * g (exp (2 * β * t) - 1) := by
  set s := exp (2 * β * t) - 1 with heq
  have hMs : M < s := cutoff_lt_of_time_lt hβ hM ht
  have hs : 8 < s := hM.trans_lt hMs
  have hexp : exp (6 * β * t) = (s + 1) ^ 3 := by
    rw [heq, sub_add_cancel, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsmall := exp_absorbs_polynomial hs hH
  have he : 1 ≤ exp (2 * β * t) := by linarith
  have hgs : 0 ≤ g s := le_trans (by positivity) (hg s hMs)
  rw [hexp]
  calc
    _ < (2 * β) * (K / s ^ 6 * exp (-H * s ^ 3)) := by
      rw [div_eq_mul_inv, mul_assoc (2 * β), mul_assoc K]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsmall hK) (by positivity)
    _ ≤ (2 * β) * g s := mul_le_mul_of_nonneg_left (hg s hMs) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (2 * β)]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hgs he) (by positivity)

private lemma hasDerivAt_timeChange (β t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (2 * β * t) - 1) (2 * β * exp (2 * β * t)) t := by
  simpa [mul_comm] using ((((hasDerivAt_id t).const_mul (2 * β)).exp).sub_const 1)

/-- **Lower bound for the suprathreshold Ornstein–Uhlenbeck first-passage density.**
Let `β > 0`, `σ > 0` and `x₀ > θ > 0`. Write the solution of
`dX = -β X dt + σ dW`, `X(0) = x₀`, as `X(t) = x₀ exp(-β t) + Y(t)`, where
`Y` is a zero-start Ornstein–Uhlenbeck process with continuous paths.
There exists a pointwise density `ρ`: at every positive time it is the derivative
of the distribution function of `firstPassageTime`. This identifies its values
pointwise, rather than only up to almost-everywhere equality.
Infinite hitting times remain outside every finite-time distribution event.

For `K = 512 / (9π) * (x₀ / θ - 1)`, `H = β / 32 * (θ / σ)²` and
`u = log(1 + max {8, 1 + x₀² / θ², 8σ² / (βθ²)}) / (2β)`, every `t > u`
satisfies the strict bound `ρ(t) > 2β K exp(-(1 + H) exp(6β t))`.

Source: Peter J. Thomas, "A Lower Bound for the First Passage Time Density of the
Suprathreshold Ornstein-Uhlenbeck Process", Journal of Applied Probability 48 (2011),
420–434, doi:10.1239/jap/1308662636; arXiv:1101.3915, Theorem 1 and Section 3. -/
public theorem firstPassageDensity_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β σ x₀ θ : ℝ)
    (hβ : 0 < β) (hσ : 0 < σ) (hθ : 0 < θ) (hx₀ : θ < x₀)
    (Y : ℝ≥0 → Ω → ℝ) (hY : IsOrnsteinUhlenbeckFromZero β σ Y P)
    (hcont : ∀ ω, Continuous fun t => Y t ω) :
    let K : ℝ := 512 / (9 * π) * (x₀ / θ - 1)
    let H : ℝ := β / 32 * (θ / σ) ^ 2
    let u : ℝ := log (1 + max (max 8 (1 + x₀ ^ 2 / θ ^ 2))
      (8 * σ ^ 2 / (β * θ ^ 2))) / (2 * β)
    ∃ ρ : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → HasDerivAt
        (fun s : ℝ => (P {ω | firstPassageTime β x₀ θ Y ω ≤
          (s.toNNReal : WithTop ℝ≥0)}).toReal) (ρ t) t) ∧
      ∀ t : ℝ, u < t → 2 * β * K * exp (-(1 + H) * exp (6 * β * t)) < ρ t
    := by
  let B := brownianOfOU β σ Y
  let b := boundary β σ x₀ θ
  have hB : IsBrownianReal B P := brownianOfOU_isBrownianReal hβ hσ hY hcont
  have hBc : ∀ ω, Continuous (B · ω) := brownianOfOU_continuous hcont
  let M : ℝ := max (max 8 (1 + x₀ ^ 2 / θ ^ 2)) (8 * σ ^ 2 / (β * θ ^ 2))
  let K : ℝ := 512 / (9 * π) * (x₀ / θ - 1)
  let H : ℝ := β / 32 * (θ / σ) ^ 2
  let F (s : ℝ) : ℝ := (P {ω | boundaryHittingTime b B ω ≤
    (s.toNNReal : WithTop ℝ≥0)}).toReal
  have hM : 8 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hK : 0 < K := by
    have hgap : 1 < x₀ / θ := (lt_div_iff₀ hθ).2 (by simpa using hx₀)
    unfold K
    positivity
  have hH : 0 ≤ H := by unfold H; positivity
  let q := sqrt (2 * β) / σ
  have hq : 0 < q := by unfold q; positivity
  have hb : b = fun s : ℝ≥0 => sqrtBoundary (q * θ) (q * x₀) s := by
    funext s
    unfold b boundary sqrtBoundary q
    ring
  have hBc' := isBrownianReal_completion hB hBc
  have : IsProbabilityMeasure P.completion := (hBc'.hasLaw_eval 0).isProbabilityMeasure
  have hBm (r : ℝ≥0) : Measurable (fun ω : NullMeasurableSpace Ω P => B r ω) :=
    (hB.aemeasurable r).nullMeasurable.measurable'
  have hdens (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ F s := by
    have hd := differentiableAt_sqrtBoundary_hittingCDF hBc' hBm hBc
      (mul_lt_mul_of_pos_left hx₀ hq) hs
    unfold F
    rw [hb]
    exact hd
  have hBrownian : ∃ g : ℝ → ℝ,
      (∀ s, 0 < s → HasDerivAt F (g s) s) ∧
      ∀ s, M < s → K / s ^ 6 * exp (-H * s ^ 3) ≤ g s := by
    refine ⟨deriv F, fun s hs => (hdens s hs).hasDerivAt, ?_⟩
    intro s hs
    have h8 : 8 ≤ s := hM.trans hs.le
    have hs₀ : 0 < s := by linarith
    have hcut : 8 * σ ^ 2 / (β * θ ^ 2) < s := (le_max_right _ _).trans_lt hs
    have hratio : 1 + x₀ ^ 2 / θ ^ 2 < s :=
      ((le_max_right (8 : ℝ) _).trans (le_max_left _ _)).trans_lt hs
    have hcoeff : (q * θ) ^ 2 = 2 * β * θ ^ 2 / σ ^ 2 := by
      unfold q
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      ring
    have ha : 0 < q * θ := mul_pos hq hθ
    have hat : 16 ≤ (q * θ) ^ 2 * s := by
      rw [hcoeff, div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [(div_lt_iff₀ (by positivity : 0 < β * θ ^ 2)).1 hcut]
    have hquot : (q * x₀) / (q * θ) = x₀ / θ := by field_simp
    have hct : ((q * x₀) / (q * θ)) ^ 2 ≤ 1 + s := by
      rw [hquot, div_pow]
      linarith
    have hH' : (q * θ) ^ 2 / 64 = H := by
      unfold H
      rw [hcoeff, div_pow]
      ring
    have hK' : 512 / (9 * π) * ((q * x₀ - q * θ) / (q * θ)) = K := by
      rw [sub_div, hquot, div_self ha.ne']
    have hdg : HasDerivAt (fun x : ℝ => (P.completion {ω |
        boundaryHittingTime (fun r => sqrtBoundary (q * θ) (q * x₀) r) B ω ≤
          (x.toNNReal : WithTop ℝ≥0)}).toReal) (deriv F s) s := by
      have heq : (fun x : ℝ => (P.completion {ω |
          boundaryHittingTime (fun r => sqrtBoundary (q * θ) (q * x₀) r) B ω ≤
            (x.toNNReal : WithTop ℝ≥0)}).toReal) = F := by
        unfold F
        rw [hb]
        rfl
      rw [heq]
      exact (hdens s hs₀).hasDerivAt
    have hl := sqrtBoundary_density_lower hBc' hBm hBc ha
      (mul_lt_mul_of_pos_left hx₀ hq) h8 hat hct hdg
    have hcomp := compare_density_bounds h8 hat (show 0 ≤ (q * x₀ - q * θ) / (q * θ) from
      div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx₀.le hq.le)) ha.le)
    rw [hH', hK'] at hcomp
    exact hcomp.trans hl
  obtain ⟨g, hd, hl⟩ := hBrownian
  refine ⟨fun t => (2 * β * exp (2 * β * t)) * g (exp (2 * β * t) - 1), ?_, ?_⟩
  · intro t ht
    have he : 0 < exp (2 * β * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
    have hcomp := (hd _ he).comp t (hasDerivAt_timeChange β t)
    rw [mul_comm (g (exp (2 * β * t) - 1))] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with v hv
    change 0 < v at hv
    unfold Function.comp F
    congr 2
    ext ω
    rw [← brownianClock_toNNReal β v hv.le]
    exact firstPassageTime_le_iff hβ hσ hcont ω v.toNNReal
  · exact fun _ ht => density_bound_timeChange hβ hK hH hM hl ht

end WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted
