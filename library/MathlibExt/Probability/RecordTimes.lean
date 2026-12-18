/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
import MathlibExt.Probability.OptimalStopping.SecretaryOptimality
public import MathlibExt.Probability.PairwiseIndepSLLN
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Upper records of an independent, identically distributed continuous sample

The ranks of any finite prefix have the uniform permutation law. Among permutations with a
specified pattern of earlier records, the last observed rank is best so far a fraction $1/k$
of the time at observation $k$. Iteration gives joint independence, not just pairwise
independence. The strong law for indicator sums then gives the logarithmic growth rate.
-/

open MeasureTheory Finset Filter Topology
open MathlibExt.Probability.Statistics.Measurement (sampleRank sampleRank_lt_sampleRank_iff)
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*}

/-- **Upper record event.** Observation $k+1$ of a real sequence sets an upper record if it
strictly exceeds every one of the first $k$ observations. The first observation is a record.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.3.10, p. 72](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=80). -/
@[expose] public def upperRecord (X : ℕ → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ j < k, X j ω < X k ω}

private def recordPattern {m : ℕ} {α : Type*} [LT α] (s : Finset ℕ) (v : Fin m → α) : Prop :=
  ∀ k : Fin m, k.val ∈ s → ∀ j < k, v j < v k

open scoped Classical in
private lemma card_recordPattern (m : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k < m) :
    #{σ : Equiv.Perm (Fin m) | recordPattern s σ} * (∏ k ∈ s, (k + 1)) = m.factorial := by
  induction s using Finset.induction_on_max with
  | empty => simp [recordPattern, Fintype.card_perm]
  | insert a s hlt ih =>
    have ha : a < m := hs _ (mem_insert_self ..)
    have ha' : a ∉ s := fun h ↦ (hlt _ h).false
    have decomp (σ : Equiv.Perm (Fin m)) : recordPattern (insert a s) σ ↔
        recordPattern s σ ∧ ∀ j : Fin m, j.val < a → σ j < σ ⟨a, ha⟩ := by
      constructor
      · intro h
        exact ⟨fun k hk ↦ h k (mem_insert_of_mem hk), h ⟨a, ha⟩ (mem_insert_self ..)⟩
      · rintro ⟨h, hlast⟩ k hk
        rcases mem_insert.mp hk with hka | hks
        · obtain rfl : k = ⟨a, ha⟩ := Fin.ext hka
          exact hlast
        · exact h k hks
    have step := MathlibExt.Probability.Secretary.card_record_mul a ha
      (fun σ : Equiv.Perm (Fin m) ↦ recordPattern s σ) (by
        intro σ τ h
        exact forall_congr' fun k ↦ imp_congr_right fun hk ↦ forall_congr' fun j ↦
          imp_congr_right fun hj ↦ h j k (Nat.lt_trans hj (hlt _ hk)) (hlt _ hk))
    simp_rw [decomp]
    rw [prod_insert ha', ← mul_assoc, step]
    exact ih fun k hk ↦ hs k (mem_insert_of_mem hk)

variable [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {X : ℕ → Ω → ℝ}

/-- **Measurability of an upper record event.** If every observation $X_i$ of a real sequence
is measurable, then for each $k$ the event that observation $k+1$ strictly exceeds each of the
first $k$ observations is measurable. -/
public theorem measurableSet_upperRecord (hm : ∀ i, Measurable (X i)) (k : ℕ) :
    MeasurableSet (upperRecord X k) := by
  change MeasurableSet {ω | ∀ j, ∀ _ : j < k, X j ω < X k ω}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hm j) (hm k)

private lemma measureReal_inter_upperRecord (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) (s : Finset ℕ) :
    μ.real (⋂ i ∈ s, upperRecord X i) = ∏ k ∈ s, ((k : ℝ) + 1)⁻¹ := by
  classical
  let m := s.sup id + 1
  have hs (k) (hk : k ∈ s) : k < m := Nat.lt_succ_of_le (le_sup (f := id) hk)
  have := hi.isProbabilityMeasure
  have hRank := sampleRank_uniform_of_nonatomic (n := m) (hi.precomp Fin.val_injective) ν
    (fun i ↦ (hX i.val).hasLaw)
    (fun x ↦ MathlibExt.Probability.CdfContinuityPoints.cdf_continuousAt_singleton_null ν x
      hc.continuousAt)
  have hev : (⋂ i ∈ s, upperRecord X i) =
      {ω | recordPattern s (sampleRank (fun i : Fin m ↦ X i.val ω))} := by
    ext ω
    simp only [Set.mem_iInter, upperRecord, Set.mem_ofPred_eq, recordPattern,
      sampleRank_lt_sampleRank_iff]
    constructor
    · exact fun h k hk j hj ↦ h k.val hk j.val hj
    · exact fun h k hk j hj ↦ h ⟨k, hs k hk⟩ hk ⟨j, hj.trans (hs k hk)⟩ hj
  have hperm : Function.Injective (@permVec m) := fun σ τ h ↦ Equiv.ext fun i ↦
    Fin.ext (Nat.succ.inj (congrFun h i))
  rw [hev, hRank.measureReal_eq (p := recordPattern s) .of_discrete, measureReal_def,
    rankLaw, Measure.uniformOfFinset_apply, filter_image, card_image_of_injective _ hperm,
    card_image_of_injective _ hperm, card_univ, Fintype.card_perm, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have heq (σ : Equiv.Perm (Fin m)) : recordPattern s (permVec σ) ↔ recordPattern s σ := by
    simp only [recordPattern, permVec, Nat.add_lt_add_iff_right, Fin.lt_def]
  simp only [Set.mem_ofPred_eq, heq]
  rw [prod_inv_distrib]
  have hc' := congrArg (fun z : ℕ ↦ (z : ℝ)) (card_recordPattern m s hs)
  push_cast at hc'
  field_simp
  linarith

/-- **Independence and probabilities of upper records.** For independent real observations with
one common continuous distribution function, the events of setting a strict upper record are
mutually independent. Observation $k+1$ sets a record with probability $1/(k+1)$, for $k\ge0$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.3.10, pp. 72–73](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=80). -/
public theorem iIndepSet_upperRecord_and_probability (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) :
    iIndepSet (upperRecord X) μ ∧ ∀ k, μ.real (upperRecord X k) = ((k : ℝ) + 1)⁻¹ := by
  have := hi.isProbabilityMeasure
  have hprob (k : ℕ) : μ.real (upperRecord X k) = ((k : ℝ) + 1)⁻¹ := by
    simpa using measureReal_inter_upperRecord hX hi hc {k}
  refine ⟨(iIndepSet_iff_meas_biInter (measurableSet_upperRecord fun i ↦ (hX i).measurable)).2
    (fun s ↦ ?_), hprob⟩
  have h : μ.real (⋂ i ∈ s, upperRecord X i) = ∏ i ∈ s, μ.real (upperRecord X i) := by
    simpa only [hprob] using measureReal_inter_upperRecord hX hi hc s
  simpa only [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg),
    ofReal_measureReal (measure_ne_top μ _)] using congrArg ENNReal.ofReal h

/-- **Mean and variance of the record count.** For independent real observations with the same
continuous distribution function, let $R_n$ count the strict upper records among the first $n$
observations, including the first when $n>0$. Then $\mathbb E R_n=H_n$ and
$\operatorname{Var}(R_n)=H_n-\sum_{k=1}^n 1/k^2$, where $H_n=\sum_{k=1}^n 1/k$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., Example 2.3.10, pp. 72–73, states
the record probabilities and independence for a continuous distribution function; the moment
formulas are not stated there. -/
public theorem upperRecord_count_moments (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) (n : ℕ) :
    (∫ ω, partialSumIndicators (upperRecord X) n ω ∂μ) = harmonic n ∧
      variance (partialSumIndicators (upperRecord X) n) μ =
        (harmonic n : ℝ) - ∑ i ∈ range n, (((i : ℝ) + 1)⁻¹) ^ 2 := by
  have := hi.isProbabilityMeasure
  obtain ⟨hA, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  have hm := measurableSet_upperRecord (fun i ↦ (hX i).measurable)
  constructor
  · rw [integral_partialSumIndicators _ hm]
    simp [← measureReal_def, hp, harmonic]
  · rw [partialSumIndicators_eq, IndepFun.variance_sum (fun i _ ↦ memLp_indicator_one (hm i))
      (fun i _ j _ hij ↦ indepFun_indicator_of_indepSet
        (((iIndepSet_iff_iIndep _ _).1 hA).indep hij))]
    simp_rw [fun i ↦ variance_eq_sub (memLp_indicator_one (μ := μ) (hm i)), indicator_one_sq,
      fun i ↦ integral_indicator_one (μ := μ) (hm i), hp, sum_sub_distrib]
    simp [harmonic]

/-- **Logarithmic growth of the record count.** For independent real observations with one
common continuous distribution function, let $R_n$ be the number of strict upper records
among the first $n$ observations, including the first observation when $n>0$. Then
$R_n/\log n\to 1$ almost surely as $n\to\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[Theorem 2.3.11, p. 73](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=81). -/
public theorem ae_tendsto_upperRecord_count_div_log (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (∑ i ∈ range n, (upperRecord X i).indicator (1 : Ω → ℝ) ω) / Real.log n) atTop (𝓝 1) := by
  have := hi.isProbabilityMeasure
  obtain ⟨hA, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  have hmeas := measurableSet_upperRecord (fun i ↦ (hX i).measurable)
  have hexp (n : ℕ) : (∑ i ∈ range n, (μ (upperRecord X i)).toReal) = harmonic n := by
    simp [← measureReal_def, hp, harmonic]
  have hdiv : ∑' i, μ (upperRecord X i) = ⊤ := by
    by_contra h
    have hs := ENNReal.summable_toReal h
    simp_rw [← measureReal_def, hp, ← one_div] at hs
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i : ℕ ↦ by positivity)).2
      Real.tendsto_sum_range_one_div_nat_succ_atTop hs
  have h := pairwise_indep_slln hmeas
    (fun _ _ hij ↦ ((iIndepSet_iff_iIndep _ _).1 hA).indep hij) hdiv
  simp_rw [hexp] at h
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
    have ht := (Real.tendsto_harmonic_sub_log.div_atTop hlog).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at ht
    apply ht.congr'
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    change 0 < Real.log (n : ℝ) at hn
    change ((harmonic n : ℝ) - Real.log n) / Real.log n + 1 = _
    field_simp [hn.ne']
    ring
  filter_upwards [h] with ω hω
  have ht := hω.mul hratio
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop 0] with n hn
  have hpos : 0 < (harmonic n : ℝ) := by simpa [harmonic, one_div] using hn
  field_simp

end ProbabilityTheory
