/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.RandomWalkTailMeasurability

/-!
# Correlated errors when fitting cumulative incidence

Independent, square-integrable per-period errors on a probability space, with positive
variances, accumulate into partial-sum errors whose variance is the cumulative variance.
For positive horizons `0 < s < t`, nested partial sums covary by the earlier cumulative
variance, and their population correlation is the square root of the ratio of cumulative
variances. This correlation is positive, so the two sums are dependent. With constant
positive period variance, consecutive correlation at `t ≥ 2` is `√ ((t - 1) / t)` and tends
to `1`.

Source: A. A. King, M. Domenech de Cellès, F. M. G. Magpantay and P. Rohani,
"Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference
to Ebola", Proceedings of the Royal Society B (2015), §2 and §5(b),
https://doi.org/10.1098/rspb.2015.0347.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace WantedExt.Biology.CorrelatedCumulativeIncidence

/-- Partial sums of a random walk as a sum of random variables. -/
private lemma partialSum_eq_sum {Ω : Type*} (Y : ℕ → Ω → ℝ) (t : ℕ) :
    randomWalkPartialSum Y t = ∑ i ∈ Finset.range t, Y i :=
  (Finset.sum_fn _ _).symm

/-- Partial sums of square-integrable errors are square-integrable. -/
private lemma memLp_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (hLp : ∀ u, MemLp (Y u) 2 μ) (t : ℕ) :
    MemLp (randomWalkPartialSum Y t) 2 μ := by
  rw [partialSum_eq_sum]
  exact memLp_finsetSum' _ (fun u _ => hLp u)

/-- The variance of a partial sum is the sum of the period variances. -/
private lemma variance_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (t : ℕ) :
    variance (randomWalkPartialSum Y t) μ = ∑ u ∈ Finset.range t, v u := by
  have hpair : Set.Pairwise (↑(Finset.range t)) fun i j => IndepFun (Y i) (Y j) μ :=
    fun i _ j _ hij => hIndep.indepFun hij
  rw [partialSum_eq_sum, IndepFun.variance_sum (fun u _ => hLp u) hpair]
  exact Finset.sum_congr rfl fun u _ => hVar u

/-- The covariance of nested partial sums is the earlier cumulative variance. -/
private lemma covariance_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (s t : ℕ) (hst : s ≤ t) :
    covariance (randomWalkPartialSum Y s) (randomWalkPartialSum Y t) μ =
      variance (randomWalkPartialSum Y s) μ := by
  have hsub : Finset.range s ⊆ Finset.range t := Finset.range_subset_range.mpr hst
  rw [variance_partialSum μ Y v hLp hIndep hVar s]
  simp only [partialSum_eq_sum]
  rw [covariance_sum_sum' (fun u _ => hLp u) (fun u _ => hLp u)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h0 : ∀ j ∈ Finset.range t, j ≠ i → covariance (Y i) (Y j) μ = 0 :=
    fun j hj hji => (hIndep.indepFun (Ne.symm hji)).covariance_eq_zero (hLp i) (hLp j)
  have h1 : (∑ j ∈ Finset.range t, covariance (Y i) (Y j) μ)
      = covariance (Y i) (Y i) μ :=
    Finset.sum_eq_single_of_mem i (hsub hi) h0
  rw [h1, covariance_self (hLp i).aemeasurable, hVar i]

/-- Cumulative variance over a positive horizon is positive. -/
private lemma pos_cumVariance (v : ℕ → ℝ) (hv : ∀ u, 0 < v u) (n : ℕ) (hn : 0 < n) :
    0 < ∑ u ∈ Finset.range n, v u :=
  Finset.sum_pos (fun u _ => hv u) ⟨0, Finset.mem_range.mpr hn⟩

/-- Population correlation as the square root of the variance ratio. -/
private lemma div_sqrt_mul_sqrt (a b : ℝ) (ha : 0 < a) :
    a / (Real.sqrt a * Real.sqrt b) = Real.sqrt (a / b) := by
  have ha0 : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
  have hnum : a / (Real.sqrt a * Real.sqrt b)
      = (Real.sqrt a * Real.sqrt a) / (Real.sqrt a * Real.sqrt b) := by
    rw [hsq]
  rw [hnum, mul_div_mul_left _ _ ha0, ← Real.sqrt_div (le_of_lt ha) b]

/-- The population correlation of nested partial sums. -/
private lemma corr_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (s t : ℕ) (hs : 0 < s) (hst : s < t) :
    covariance (randomWalkPartialSum Y s) (randomWalkPartialSum Y t) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y s) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y t) μ)) =
      Real.sqrt ((∑ u ∈ Finset.range s, v u) / (∑ u ∈ Finset.range t, v u)) := by
  rw [covariance_partialSum μ Y v hLp hIndep hVar s t hst.le,
    variance_partialSum μ Y v hLp hIndep hVar s,
    variance_partialSum μ Y v hLp hIndep hVar t]
  exact div_sqrt_mul_sqrt _ _ (pos_cumVariance v hv s hs)

/-- The population correlation of nested partial sums is positive. -/
private lemma corrPos_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (s t : ℕ) (hs : 0 < s) (hst : s < t) :
    0 < covariance (randomWalkPartialSum Y s) (randomWalkPartialSum Y t) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y s) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y t) μ)) := by
  rw [corr_partialSum μ Y v hLp hIndep hVar hv s t hs hst]
  exact Real.sqrt_pos.mpr (div_pos (pos_cumVariance v hv s hs)
    (pos_cumVariance v hv t (lt_trans hs hst)))

/-- Nested partial sums over a positive horizon are dependent. -/
private lemma indepNeg_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (s t : ℕ) (hs : 0 < s) (hst : s < t) :
    ¬ IndepFun (randomWalkPartialSum Y s) (randomWalkPartialSum Y t) μ := by
  intro hindep
  have h0 := hindep.covariance_eq_zero (memLp_partialSum μ Y hLp s)
    (memLp_partialSum μ Y hLp t)
  rw [covariance_partialSum μ Y v hLp hIndep hVar s t hst.le,
    variance_partialSum μ Y v hLp hIndep hVar s] at h0
  exact absurd h0 (ne_of_gt (pos_cumVariance v hv s hs))

/-- With constant period variance, cumulative variance is the horizon times it. -/
private lemma cumVariance_const (v : ℕ → ℝ) (v₀ : ℝ) (hconst : ∀ u, v u = v₀)
    (t : ℕ) :
    (∑ u ∈ Finset.range t, v u) = (t : ℝ) * v₀ := by
  simp only [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- With constant period variance, cumulative variance grows linearly. -/
private lemma variance_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (v₀ : ℝ) (hconst : ∀ u, v u = v₀)
    (t : ℕ) :
    variance (randomWalkPartialSum Y t) μ = (t : ℝ) * v₀ := by
  rw [variance_partialSum μ Y v hLp hIndep hVar t]
  exact cumVariance_const v v₀ hconst t

/-- Consecutive correlation with constant period variance. -/
private lemma corrConsecutive_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (v₀ : ℝ) (hv₀ : 0 < v₀) (hconst : ∀ u, v u = v₀) (t : ℕ) (ht : 2 ≤ t) :
    covariance (randomWalkPartialSum Y (t - 1)) (randomWalkPartialSum Y t) μ /
        (Real.sqrt (variance (randomWalkPartialSum Y (t - 1)) μ) *
          Real.sqrt (variance (randomWalkPartialSum Y t) μ)) =
      Real.sqrt (((t : ℝ) - 1) / (t : ℝ)) := by
  have hs : 0 < t - 1 := by omega
  have hst : t - 1 < t := by omega
  have h1 : 1 ≤ t := by omega
  rw [corr_partialSum μ Y v hLp hIndep hVar hv (t - 1) t hs hst,
    cumVariance_const v v₀ hconst (t - 1), cumVariance_const v v₀ hconst t,
    Nat.cast_sub h1, Nat.cast_one, mul_div_mul_right _ _ (ne_of_gt hv₀)]

/-- Consecutive correlation tends to one with constant period variance. -/
private lemma tendsto_corrConsecutive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u)
    (v₀ : ℝ) (hv₀ : 0 < v₀) (hconst : ∀ u, v u = v₀) :
    Tendsto (fun t : ℕ => covariance (randomWalkPartialSum Y (t - 1))
          (randomWalkPartialSum Y t) μ /
          (Real.sqrt (variance (randomWalkPartialSum Y (t - 1)) μ) *
            Real.sqrt (variance (randomWalkPartialSum Y t) μ)))
      atTop (𝓝 (1 : ℝ)) := by
  have heq : (fun t : ℕ => covariance (randomWalkPartialSum Y (t - 1))
          (randomWalkPartialSum Y t) μ /
          (Real.sqrt (variance (randomWalkPartialSum Y (t - 1)) μ) *
            Real.sqrt (variance (randomWalkPartialSum Y t) μ))) =ᶠ[atTop]
        (fun t : ℕ => Real.sqrt (((t : ℝ) - 1) / (t : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    exact corrConsecutive_const μ Y v hLp hIndep hVar hv v₀ hv₀ hconst t ht
  refine Tendsto.congr' heq.symm ?_
  have hsub : Tendsto (fun t : ℕ => (1 : ℝ) - (t : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat
  rw [sub_zero] at hsub
  have heq2 : (fun t : ℕ => ((t : ℝ) - 1) / (t : ℝ)) =ᶠ[atTop]
      (fun t : ℕ => 1 - (t : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by
      have hne : t ≠ 0 := by omega
      exact_mod_cast hne
    rw [sub_div, div_self ht0, one_div]
  have hbase : Tendsto (fun t : ℕ => ((t : ℝ) - 1) / (t : ℝ)) atTop (𝓝 1) :=
    Tendsto.congr' heq2.symm hsub
  have hlim := hbase.sqrt
  rw [Real.sqrt_one] at hlim
  exact hlim

/-- Independent, square-integrable per-period errors `Y u` on a probability space, with
positive variances `v u`, accumulate into errors `Z t` whose variance is the sum of the first
`t` period variances. For `0 < s < t`, their covariance is the earlier cumulative variance,
and their population correlation is the square root of the ratio of cumulative variances.
This correlation is positive, and the two cumulative errors are dependent.

With constant positive period variance `v₀`, cumulative variance is `t * v₀`, consecutive
correlation at `t ≥ 2` is `sqrt ((t - 1) / t)`, and consecutive correlation tends to `1`.
Lean index `0` denotes the first reporting period: `Z t` sums indices `0, …, t - 1`.
Square integrability supplies finite second moments; no centering or identical-distribution
assumption is imposed. Population correlation is covariance divided by the product of
standard deviations. Positive horizons keep those standard deviations nonzero.

The dependence rules out treating cumulative errors as independent, identically distributed
errors. The source discusses overconfident parameter intervals and hidden lack of fit for
epidemic fits using that misspecified error model.

Source: A. A. King, M. Domenech de Cellès, F. M. G. Magpantay and P. Rohani,
"Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference
to Ebola", Proceedings of the Royal Society B (2015), §2 and §5(b),
https://doi.org/10.1098/rspb.2015.0347. -/
public theorem correlatedCumulativeIncidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    let Z := randomWalkPartialSum Y
    let V := fun n => ∑ u ∈ Finset.range n, v u
    let corr := fun s t => covariance (Z s) (Z t) μ /
      (Real.sqrt (variance (Z s) μ) * Real.sqrt (variance (Z t) μ))
    (∀ t : ℕ, variance (Z t) μ = V t) ∧
    (∀ s t : ℕ, 0 < s → s < t →
      covariance (Z s) (Z t) μ = variance (Z s) μ ∧
      corr s t = Real.sqrt (V s / V t) ∧
      0 < corr s t ∧ ¬ IndepFun (Z s) (Z t) μ) ∧
    (∀ v₀ : ℝ, 0 < v₀ → (∀ u, v u = v₀) →
      (∀ t : ℕ, variance (Z t) μ = (t : ℝ) * v₀) ∧
      (∀ t : ℕ, 2 ≤ t →
        corr (t - 1) t = Real.sqrt (((t : ℝ) - 1) / (t : ℝ))) ∧
      Tendsto (fun t : ℕ => corr (t - 1) t) atTop (𝓝 (1 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact variance_partialSum μ Y v hLp hIndep hVar t
  · intro s t hs hst
    exact ⟨covariance_partialSum μ Y v hLp hIndep hVar s t hst.le,
      corr_partialSum μ Y v hLp hIndep hVar hv s t hs hst,
      corrPos_partialSum μ Y v hLp hIndep hVar hv s t hs hst,
      indepNeg_partialSum μ Y v hLp hIndep hVar hv s t hs hst⟩
  · intro v₀ hv₀ hconst
    exact ⟨fun t => variance_const μ Y v hLp hIndep hVar v₀ hconst t,
      fun t ht => corrConsecutive_const μ Y v hLp hIndep hVar hv v₀ hv₀ hconst t ht,
      tendsto_corrConsecutive μ Y v hLp hIndep hVar hv v₀ hv₀ hconst⟩

end WantedExt.Biology.CorrelatedCumulativeIncidence
