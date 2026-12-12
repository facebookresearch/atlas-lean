/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Process.PoissonProcess

import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Renewal processes

A renewal process is specified by nonnegative i.i.d. interarrival times whose common law gives
positive probability to strictly positive gaps. The existing `PoissonProcess.arrivalTime` and
`PoissonProcess.count` also work for these gaps, including zero gaps. For `t ≥ 0`, if the set of
positive indices with epochs in `[0, t]` is finite, the count includes every such index, even when
several epochs share a time. If that set is infinite, the count returns zero. The epochs tend to
infinity almost surely. The extended mean distinguishes finite positive mean from infinite mean,
and the rate is its reciprocal, with rate zero in the infinite-mean case.

## References

* Karl Sigman, *Some basic renewal theory: The Renewal Reward Theorem*, IEOR 4106 lecture notes,
  Columbia University (2018), §1.1 and Remark 1 (p. 1).
* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4, for the exponential
  specialization, via `PoissonProcess.isPoissonProcess_count`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Renewal process.** On a probability space with measure `μ`, the real-valued gaps `gap n`
are measurable, pointwise nonnegative, independent and identically distributed, with
`μ {ω | 0 < gap 0 ω} > 0`. Index `0` of `gap` denotes the first interarrival.

The `n`-th epoch `PoissonProcess.arrivalTime gap n` is the sum of the first `n` gaps, starting with
`S₀ = 0`. For `t ≥ 0`, `PoissonProcess.count gap t` counts all `n ≥ 1` with `Sₙ ≤ t`, including
all renewals at zero but not `S₀`. The natural-valued count defaults to zero if the set being
counted is infinite. The structure records only the gap data above. Separate theorems prove
that the epochs tend to infinity almost surely (`RenewalProcess.ae_tendsto_arrivalTime`) and
that exponential gaps of rate `r > 0` make the count a Poisson process of rate `r`
(`RenewalProcess.rate_eq_and_isPoissonProcess_count`).

See Karl Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (2018), §1.1 and Remark 1,
and J. F. C. Kingman, *Poisson Processes* (1993), ch. 4. -/
structure RenewalProcess (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- The gaps, with the first gap at index zero. -/
  gap : ℕ → Ω → ℝ
  /-- Each gap is measurable. -/
  measurable_gap : ∀ n, Measurable (gap n)
  /-- Each gap is nonnegative at every sample point. -/
  gap_nonneg : ∀ n ω, 0 ≤ gap n ω
  /-- The gaps are mutually independent. -/
  indep_gap : iIndepFun gap μ
  /-- Every gap has the law of the first gap. -/
  identDistrib_gap : ∀ n, IdentDistrib (gap n) (gap 0) μ μ
  /-- A strictly positive first gap has positive probability. -/
  measure_gap_pos : 0 < μ {ω | 0 < gap 0 ω}

namespace RenewalProcess

variable (p : RenewalProcess μ)

/-- **Mean interarrival time.** The extended nonnegative expectation of the first gap; it can be
infinite even though every gap is real-valued. -/
noncomputable def meanGap : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (p.gap 0 ω) ∂μ

/-- **Renewal rate.** Take the reciprocal of the extended mean gap, then project to `ℝ`.
In particular, an infinite mean gives rate zero. That the mean is never zero is the separate
theorem `RenewalProcess.meanGap_pos`. -/
noncomputable def rate : ℝ := (p.meanGap⁻¹).toReal

/-- **Positive recurrence.** The mean interarrival time is strictly positive and finite. -/
def IsPositiveRecurrent : Prop := 0 < p.meanGap ∧ p.meanGap < ⊤

/-- **Null recurrence.** The mean interarrival time is infinite. -/
def IsNullRecurrent : Prop := p.meanGap = ⊤

private theorem exists_pos_measure_le_gap :
    ∃ ε > (0 : ℝ), 0 < μ {ω | ε ≤ p.gap 0 ω} := by
  let s (n : ℕ) : Set Ω := {ω | 1 / ((n : ℝ) + 1) ≤ p.gap 0 ω}
  have hUnion : (⋃ n, s n) = {ω | 0 < p.gap 0 ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, s]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      exact ⟨n, hn.le⟩
  have hpos : μ (⋃ n, s n) ≠ 0 := by
    rw [hUnion]
    exact p.measure_gap_pos.ne'
  obtain ⟨n, hn⟩ := MeasureTheory.exists_measure_pos_of_not_measure_iUnion_null hpos
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- **Divergence of renewal epochs.** For a renewal process, the epochs tend to infinity almost
surely, even when the interarrival law has an atom at zero or an infinite mean. -/
theorem ae_tendsto_arrivalTime :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ PoissonProcess.arrivalTime p.gap n ω) atTop atTop := by
  obtain ⟨ε, hε, hpos⟩ := p.exists_pos_measure_le_gap
  let s (n : ℕ) := p.gap n ⁻¹' Ici ε
  have hsm (n : ℕ) : MeasurableSet (s n) := p.measurable_gap n measurableSet_Ici
  have hind : iIndepSet s μ := (iIndepSet_iff_meas_biInter hsm).2 fun I ↦
    p.indep_gap.measure_inter_preimage_eq_mul I (fun _ _ ↦ measurableSet_Ici)
  have hsum : (∑' n, μ (s n)) = ⊤ := by
    have hsame (n : ℕ) : μ (s n) = μ (s 0) :=
      (p.identDistrib_gap n).measure_mem_eq measurableSet_Ici
    simp_rw [hsame]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have hae : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hsm)).2
      (measure_limsup_eq_one hsm hind hsum)
  filter_upwards [hae] with ω hω
  have hfreq : ∃ᶠ n in atTop, ε ≤ p.gap n ω := mem_limsup_iff_frequently_mem.mp hω
  have hmono := PoissonProcess.arrivalTime_mono p.gap ω (fun n ↦ p.gap_nonneg n ω)
  apply tendsto_atTop_atTop_of_monotone' hmono
  intro hbound
  have hlim := tendsto_atTop_ciSup hmono hbound
  have hlim' := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hgap : Tendsto (fun n ↦ p.gap n ω) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, PoissonProcess.arrivalTime_succ, add_sub_cancel_left,
      sub_self] using hlim'
  exact hfreq ((hgap.eventually (eventually_lt_nhds hε)).mono fun _ h ↦ not_le.mpr h)

/-- **Strict positivity of the mean gap.** The mean is positive in `ℝ≥0∞`, by positive
probability of a strictly positive first gap. -/
theorem meanGap_pos : 0 < p.meanGap := by
  rw [meanGap, lintegral_pos_iff_support (p.measurable_gap 0).ennreal_ofReal]
  simpa only [Function.support, ne_eq, ENNReal.ofReal_eq_zero, not_le] using p.measure_gap_pos

/-- **Mean gap computed from its law.** If the first gap has law `ν`, its extended mean is
computed by integrating the nonnegative embedding against `ν`. -/
theorem meanGap_eq_of_hasLaw {ν : Measure ℝ} (h : HasLaw (p.gap 0) ν μ) :
    p.meanGap = ∫⁻ x, ENNReal.ofReal x ∂ν :=
  h.lintegral_comp (measurable_id.ennreal_ofReal.aemeasurable)

/-- **Mean gap of an integrable interarrival.** For an integrable first gap, the extended mean
is the nonnegative embedding of its real integral. -/
theorem meanGap_eq_of_integrable (h : Integrable (p.gap 0) μ) :
    p.meanGap = ENNReal.ofReal (∫ ω, p.gap 0 ω ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (p.gap_nonneg 0))).symm

/-- **Real formula for the rate.** Project the extended mean to the reals and take its inverse;
Lean's real inverse of zero agrees with the zero rate convention when the mean is infinite. -/
theorem rate_eq_inv_toReal_meanGap : p.rate = p.meanGap.toReal⁻¹ := by
  rw [rate, ENNReal.toReal_inv]

/-- **Integrability criterion for positive recurrence.** The process is positive recurrent
exactly when its first gap is integrable. -/
theorem isPositiveRecurrent_iff_integrable : p.IsPositiveRecurrent ↔ Integrable (p.gap 0) μ := by
  rw [IsPositiveRecurrent, and_iff_right p.meanGap_pos, meanGap,
    ← hasFiniteIntegral_iff_ofReal (ae_of_all μ (p.gap_nonneg 0))]
  exact ⟨fun h ↦ ⟨(p.measurable_gap 0).aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

/-- **Zero rate and null recurrence.** The rate is zero exactly when the mean gap is infinite. -/
theorem rate_eq_zero_iff : p.rate = 0 ↔ p.IsNullRecurrent := by
  simp [rate_eq_inv_toReal_meanGap, IsNullRecurrent, ENNReal.toReal_eq_zero_iff, p.meanGap_pos.ne']

/-- **Exponential renewal processes are Poisson.** If the first gap has the exponential law of
rate `r > 0` (mean `1/r`), the renewal rate is `r`, and the count is a Poisson process of that
rate. -/
theorem rate_eq_and_isPoissonProcess_count {r : ℝ≥0} (hr : 0 < r)
    (h : HasLaw (p.gap 0) (expMeasure r) μ) :
    p.rate = (r : ℝ) ∧ IsPoissonProcess (PoissonProcess.count p.gap) r μ := by
  have hr' : 0 < (r : ℝ) := hr
  refine ⟨?_, PoissonProcess.isPoissonProcess_count hr
    (fun n ↦ (p.identDistrib_gap n).symm.hasLaw h) p.indep_gap⟩
  rw [rate_eq_inv_toReal_meanGap, meanGap_eq_of_integrable p
    (h.integrable (integrable_id_expMeasure hr')), h.integral_eq_inv_of_expMeasure hr',
    ENNReal.toReal_ofReal (inv_nonneg.mpr hr'.le), inv_inv]

end RenewalProcess
end ProbabilityTheory
