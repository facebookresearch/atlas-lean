/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Transfer
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of finite observations

Extract a law on the compact product of unit intervals indexed by a countable dense
sequence of times. The second moment bound makes the coordinate variables Cauchy in L²
along sequences of times approaching a fixed time. Almost surely convergent subsequences
at each requested time and the same second moment bound for the prelimit processes give
joint convergence for arbitrary finite lists of times.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable (R : Regime)

private lemma second_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ s t : ℝ≥0,
      (∫ ω, (R.localized K t ω - R.localized K s ω) ^ 2 ∂R.inputs K) ≤ C * dist t s := by
  obtain ⟨C, hC, h, _⟩ := R.increment_moments
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with K hk
  have hu (s t : ℝ≥0) (hst : s ≤ t) :
      (∫ ω, (R.localized K t ω - R.localized K s ω) ^ 2 ∂R.inputs K) ≤ C * dist t s := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)), mul_comm]
    simpa using hk s t _ (R.pastWeight_one K s) s.coe_nonneg hst
  intro s t
  rcases le_total s t with h | h
  · exact hu s t h
  · simpa only [sub_sq_comm (R.localized K s _), dist_comm s t] using hu t s h

private abbrev Observations := ℕ → Set.Icc (0 : ℝ) 1

private def project (i : ℕ) (z : Observations) : ℝ := z i

private lemma continuous_project (i : ℕ) : Continuous (project i) :=
  continuous_subtype_val.comp (continuous_apply i)

private lemma project_limit (P : Measure Observations) [IsProbabilityMeasure P]
    {d : ℕ → ℝ≥0} (hd : DenseRange d) {C : ℝ} (hC : 0 < C)
    (h : ∀ i j, (∫ z, (project i z - project j z) ^ 2 ∂P) ≤ C * dist (d i) (d j))
    (t : ℝ≥0) :
    ∃ (v : ℕ → ℕ) (X : Observations → ℝ), Tendsto (d ∘ v) atTop (𝓝 t) ∧ Measurable X ∧
      (∀ z, X z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ z ∂P, Tendsto (fun n => project (v n) z) atTop (𝓝 (X z)) := by
  obtain ⟨r, hr, ht⟩ := mem_closure_iff_seq_limit.mp (hd t)
  choose v hv using hr
  have hp (i) : MemLp (project i) 2 P := by
    refine MemLp.of_bound (continuous_project i).measurable.aestronglyMeasurable 1
      (.of_forall fun z => ?_)
    rw [project, Real.norm_of_nonneg (z i).2.1]
    exact (z i).2.2
  let Y (i) := (hp i).toLp (project i)
  have hY (i j) : dist (Y i) (Y j) ^ 2 ≤ C * dist (d i) (d j) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h i j)
    filter_upwards [Lp.coeFn_sub (Y i) (Y j), (hp i).coeFn_toLp, (hp j).coeFn_toLp]
      with z hz hi hj
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hz, Pi.sub_apply]
    exact congrArg (fun a : ℝ => a ^ 2) (congrArg₂ (· - ·) hi hj)
  have hc : CauchySeq (Y ∘ v) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε ^ 2 / C) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hu := hY (v i) (v j)
    rw [hv, hv] at hu
    have hh := (lt_div_iff₀' hC).mp (hn i hi j hj)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hu.trans_lt hh)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨l, hl, hl'⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  let X (z : Observations) := max 0 (min 1 (g z))
  refine ⟨v ∘ l, X, ?_,
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable g).measurable),
    fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  · simpa only [Function.comp_def, hv] using ht.comp hl.tendsto_atTop
  filter_upwards [hl', ae_all_iff.mpr fun i => (hp i).coeFn_toLp] with z hz he
  have hh : Tendsto (fun n => project (v (l n)) z) atTop (𝓝 (g z)) :=
    hz.congr' (.of_forall fun n => he _)
  have hm : g z ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hh (.of_forall fun n => (z _).property)
  simpa only [Function.comp_def, X, min_eq_right hm.2, max_eq_right hm.1] using hh

private def sample (d : ℕ → ℝ≥0) (K : ℕ) (ω : Sample (ℕ × ℕ)) : Observations :=
  fun i => ⟨R.localized K (d i) ω, R.localized_mem ..⟩

private lemma measurable_sample (d : ℕ → ℝ≥0) (K : ℕ) : Measurable (R.sample d K) :=
  measurable_pi_iff.mpr fun i => (R.measurable_localized K (d i)).subtype_mk

private lemma approximate_times {ι : Type*} [Fintype ι] (s : ι → ℕ → ℝ≥0)
    (r : ι → ℝ≥0) (hs : ∀ i, Tendsto (s i) atTop (𝓝 (r i)))
    (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∃ A : Set (Sample (ℕ × ℕ)),
      MeasurableSet A ∧ (R.inputs K).real A ≤ ε ∧ ∀ ω ∉ A,
        edist (fun i => R.localized K (r i) ω)
          (fun i => R.localized K (s i n) ω) ≤ ENNReal.ofReal δ := by
  obtain ⟨C, _, hC⟩ := R.second_bound
  have hh : Tendsto (fun n => ∑ i, C * dist (r i) (s i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ =>
      ((tendsto_const_nhds (x := r i)).dist (hs i)).const_mul C)
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε * δ ^ 2 by positivity))] with n hn
  filter_upwards [hC] with K hk
  let A (i : ι) := {ω | δ < |R.localized K (r i) ω - R.localized K (s i n) ω|}
  have ha (i) : MeasurableSet (A i) := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((R.measurable_localized K _).sub (R.measurable_localized K _)))
  refine ⟨⋃ i, A i, MeasurableSet.iUnion ha, ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le A).trans ?_
    apply le_of_mul_le_mul_right _ (by positivity : 0 < δ ^ 2)
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_of_lt hn)
    have hi := R.integrable_increment K (s i n) (r i) 2
    rw [← smul_eq_mul, ← setIntegral_const]
    refine le_trans (setIntegral_mono_on (integrable_const _) hi.integrableOn (ha i) ?_)
      ((setIntegral_le_integral hi (.of_forall fun _ => by dsimp; positivity)).trans (hk _ _))
    intro ω hω
    exact (pow_le_pow_left₀ hd.le (le_of_lt hω) 2).trans_eq (sq_abs _)
  · intro ω hω
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff hd.le).mpr fun i => ?_)
    rw [Real.dist_eq]
    exact le_of_not_gt fun h => hω (Set.mem_iUnion.mpr ⟨i, h⟩)

private lemma lift_samples {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {d : ℕ → ℝ≥0} (hd : DenseRange d) {P : Measure Observations} [IsProbabilityMeasure P]
    (hc : TendstoInDistribution (fun n => R.sample d (k n)) atTop id (fun n => R.inputs (k n)) P) :
    ∃ W : ℝ≥0 → Observations → ℝ, (∀ t, Measurable (W t)) ∧
      (∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) ∧ R.FiniteConvergence k P W := by
  obtain ⟨C, hC, h⟩ := R.second_bound
  have hp (i j) : (∫ z, (project i z - project j z) ^ 2 ∂P) ≤ C * dist (d i) (d j) := by
    let g := BoundedContinuousFunction.mkOfCompact
      (⟨fun z => (project i z - project j z) ^ 2,
        ((continuous_project i).sub (continuous_project j)).pow 2⟩ : C(Observations, ℝ))
    have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hc.forall_aemeasurable hc.aemeasurable_limit).mp hc g
    apply le_of_tendsto ht
    filter_upwards [hk.eventually h] with n hn using hn (d j) (d i)
  choose v W hv hm hw he using project_limit P hd hC hp
  refine ⟨W, hm, hw, ?_⟩
  intro ι _ r
  let F (n : ℕ) (z : Observations) (i : ι) := project (v (r i) n) z
  refine distribution_of_approximations (fun j =>
    (measurable_pi_iff.mpr fun i => R.measurable_localized (k j) (r i)).aemeasurable)
    (measurable_pi_iff.mpr fun i => hm (r i)).aemeasurable
    (fun n j ω => F n (R.sample d (k j) ω)) F ?_ ?_ ?_
  · intro n
    exact hc.continuous_comp (g := F n) (continuous_pi fun i => continuous_project _)
  · filter_upwards [ae_all_iff.mpr fun i => he (r i)] with z hz
    exact tendsto_pi_nhds.mpr hz
  · intro δ ε hδ hε
    filter_upwards [R.approximate_times (fun i => d ∘ v (r i)) r (fun i => hv _) δ ε hδ hε]
      with n hn
    filter_upwards [hk.eventually hn] with j hj
    obtain ⟨A, ha, hb, he⟩ := hj
    exact ⟨A, ha, hb, .of_forall he⟩

/-- Given any sequence of capacities tending to infinity, some strictly increasing
subsequence of indices gives convergence of all finite observations of the localized
process to those of a process with measurable time sections and values in `[0,1]` on
a probability space in the lowest universe. -/
theorem subsequence_finite {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ (l : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ), StrictMono l ∧
      (∀ t, Measurable (W t)) ∧ (∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      R.FiniteConvergence (k ∘ l) P W := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let μ (n : ℕ) : ProbabilityMeasure Observations :=
    ⟨(R.inputs (k n)).map (R.sample d (k n)),
      inferInstance⟩
  obtain ⟨P, l, hl, hp⟩ := CompactSpace.tendsto_subseq μ
  have hc : TendstoInDistribution (fun n => R.sample d (k (l n))) atTop id
      (fun n => R.inputs (k (l n))) (P : Measure Observations) := by
    refine ⟨(fun j => (R.measurable_sample d _).aemeasurable), measurable_id.aemeasurable, ?_⟩
    have he : (⟨(P : Measure Observations).map id, inferInstance⟩ :
        ProbabilityMeasure Observations) = P := by
      apply Subtype.ext
      exact Measure.map_id
    rw [he]
    exact hp
  obtain ⟨W, hm, hw, h⟩ := R.lift_samples (hk.comp hl.tendsto_atTop) hd hc
  exact ⟨l, Observations, inferInstance, P, inferInstance, W, hl, hm, hw, h⟩

end

end MathlibExt.Probability.LogisticBranching.Regime
