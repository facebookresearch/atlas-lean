/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.UnitInterval

/-!
# Pedigree-based per-site mutation rates

A diploid offspring receives two copies of each site. At fixed trio depths, a mutation on a
transmitted copy is called with a site-specific probability. The expected number of *true*
detections is the common per-copy mutation probability times the effective number of transmitted
copies. False calls are not true detections; the observed estimator corrects the candidate count
by a supplied false-discovery fraction. The unit counted is a transmitted copy, not a site counted
once even if both copies mutated. No unbiasedness of plug-in corrections is asserted.

Reference: L. A. Bergeron et al., *The Mutationathon highlights the importance of reaching
standardization in estimates of pedigree-based germline mutation rates*, eLife 11 (2022), e73577,
[Step 5: Mutation rate estimation](https://doi.org/10.7554/eLife.73577), including “Callable
genome” and “Assessing false-negatives”. In the latter section Bergeron et al. credit the sum of
site-specific detection probabilities conditional on trio depths to S. Besenbacher, C. Hvilsom,
T. Marques-Bonet, T. Mailund and M. H. Schierup, *Direct estimation of mutations in great apes
reconciles phylogenetic dating*, Nature Ecology & Evolution 3 (2019), 286–292,
[doi:10.1038/s41559-018-0778-x](https://doi.org/10.1038/s41559-018-0778-x).
Extrapolation outside the surveyed sites requires comparable mutation rates there.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.PedigreeSiteRate

/-- Effective number of transmitted copies: weight each opportunity by the probability that a
true mutation there would pass all filters, at the fixed site depths. -/
def effectiveExposure {S : Type*} (sites : Finset S) (pass : S → unitInterval) : ℝ :=
  ∑ i ∈ sites ×ˢ (Finset.univ : Finset (Fin 2)), (pass i.1 : ℝ)

/-- Each site contributes its pass probability twice, once for each transmitted copy. -/
theorem effectiveExposure_eq_two_mul_sum {S : Type*} (sites : Finset S) (pass : S → unitInterval) :
    effectiveExposure sites pass = 2 * ∑ s ∈ sites, (pass s : ℝ) := by
  simp [effectiveExposure, Finset.sum_product, Finset.mul_sum]

/-- Events for a single trio at fixed site depths. `called` describes candidate calls and need not
imply `mutation`: a true detection requires both events on the same transmitted copy. -/
structure Observation (S Ω : Type*) [MeasurableSpace Ω] where
  /-- The transmitted copy carries a new mutation. -/
  mutation : S × Fin 2 → Set Ω
  /-- The pipeline reports a candidate on this copy. -/
  called : S × Fin 2 → Set Ω
  measurable_mutation : ∀ i, MeasurableSet (mutation i)
  measurable_called : ∀ i, MeasurableSet (called i)

/-- Set of candidate copies at the surveyed sites in outcome `ω`, including false calls. -/
def Observation.candidates {S Ω : Type*} [MeasurableSpace Ω] (obs : Observation S Ω)
    (sites : Finset S) (ω : Ω) : Finset (S × Fin 2) := by
  classical
  exact (sites ×ˢ (Finset.univ : Finset (Fin 2))).filter fun i => ω ∈ obs.called i

/-- Number of surveyed copies both mutated and called in outcome `ω`. -/
def Observation.trueDetections {S Ω : Type*} [MeasurableSpace Ω] (obs : Observation S Ω)
    (sites : Finset S) (ω : Ω) : ℕ := by
  classical
  exact ((obs.candidates sites ω).filter fun i => ω ∈ obs.mutation i).card

/-- Number of surveyed copies called but not mutated in outcome `ω`. -/
def Observation.falseCalls {S Ω : Type*} [MeasurableSpace Ω] (obs : Observation S Ω)
    (sites : Finset S) (ω : Ω) : ℕ := by
  classical
  exact ((obs.candidates sites ω).filter fun i => ω ∉ obs.mutation i).card

/-- If `fdr` equals the false-call count divided by the candidate count, then multiplying the
candidate count by `1 − fdr` gives the realized true-detection count. With no candidates both
counts are zero, and the ratio in the hypothesis is zero by convention. An FDR estimated from a
validation subset need not satisfy this exactness hypothesis. -/
theorem Observation.correctedCount_of_exactFDR {S Ω : Type*} [MeasurableSpace Ω]
    (obs : Observation S Ω) (sites : Finset S) (ω : Ω) (fdr : unitInterval)
    (hexact : (fdr : ℝ) = obs.falseCalls sites ω / ((obs.candidates sites ω).card : ℝ)) :
    (obs.candidates sites ω).card * (1 - (fdr : ℝ)) = obs.trueDetections sites ω := by
  classical
  rcases (obs.candidates sites ω).eq_empty_or_nonempty with he | hn
  · simp [trueDetections, he]
  · let calls := obs.candidates sites ω
    have hpart : obs.trueDetections sites ω + obs.falseCalls sites ω = calls.card :=
      calls.card_filter_add_card_filter_not (fun i => ω ∈ obs.mutation i)
    have hpos : (calls.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hn).ne'
    rw [hexact]
    change (calls.card : ℝ) * (1 - _ / calls.card) = _
    rw [mul_sub, mul_one, mul_comm (calls.card : ℝ), div_mul_cancel₀ _ hpos]
    exact sub_eq_of_eq_add (by exact_mod_cast hpart.symm)

private theorem Observation.cast_trueDetections {S Ω : Type*} [MeasurableSpace Ω]
    (obs : Observation S Ω) (sites : Finset S) (ω : Ω) :
    (obs.trueDetections sites ω : ℝ) = ∑ i ∈ sites ×ˢ (Finset.univ : Finset (Fin 2)),
      (obs.mutation i ∩ obs.called i).indicator (1 : Ω → ℝ) ω := by
  classical
  simp [trueDetections, candidates, Finset.filter_filter, Set.indicator_apply, Finset.sum_boole,
    and_comm]

/-- Under a probability law, suppose every surveyed copy has the same mutation probability `rate`
and, when `rate ≠ 0`, its call probability conditional on mutation is the site's `pass` value.
Then the expected number of copies both mutated and called is `rate` times effective exposure.
No independence between copies, sites, or filtering decisions is required. -/
theorem Observation.integral_trueDetections {S Ω : Type*} [MeasurableSpace Ω]
    (obs : Observation S Ω) (P : Measure Ω) [IsProbabilityMeasure P] (sites : Finset S)
    (rate : unitInterval) (pass : S → unitInterval)
    (hmut : ∀ i : S × Fin 2, i.1 ∈ sites → P.real (obs.mutation i) = rate)
    (hpass : ∀ i : S × Fin 2, i.1 ∈ sites → rate ≠ 0 →
      (P[|obs.mutation i]).real (obs.called i) = pass i.1) :
    ∫ ω, (obs.trueDetections sites ω : ℝ) ∂P = rate * effectiveExposure sites pass := by
  simp_rw [obs.cast_trueDetections]
  rw [integral_finsetSum (f := fun i => (obs.mutation i ∩ obs.called i).indicator (1 : Ω → ℝ)) _
    fun i _ => (integrable_const (1 : ℝ)).indicator
      ((obs.measurable_mutation i).inter (obs.measurable_called i)),
    effectiveExposure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs := (Finset.mem_product.mp hi).1
  have hm := obs.measurable_mutation i
  rw [integral_indicator_one (hm.inter (obs.measurable_called i)), measureReal_def,
    ← cond_mul_eq_inter hm (obs.called i) P, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hmut i hs]
  by_cases hr : rate = 0
  · simp [hr]
  · rw [hpass i hs hr, mul_comm]

/-- Perfect sensitivity at all `L` surveyed haploid sites gives effective exposure `2L`. -/
@[simp] theorem effectiveExposure_perfect {S : Type*} (sites : Finset S) :
    effectiveExposure sites (fun _ => 1) = 2 * sites.card := by
  simp [effectiveExposure_eq_two_mul_sum]

/-- Mean loss of sensitivity `1 − pass` over the callable sites only. The empty mask has mean
zero by convention; this is not evidence of zero loss. -/
def residualFNR {S : Type*} (callable : Finset S) (pass : S → unitInterval) : unitInterval := by
  refine ⟨(∑ s ∈ callable, (1 - (pass s : ℝ))) / callable.card, unitInterval.div_mem ?_ ?_ ?_⟩
  · exact Finset.sum_nonneg fun s _ => sub_nonneg.mpr (pass s).2.2
  · exact Nat.cast_nonneg _
  · calc
      _ ≤ ∑ _s ∈ callable, (1 : ℝ) := Finset.sum_le_sum fun s _ =>
        sub_le_self _ (pass s).2.1
      _ = _ := by simp

/-- If the callable mask is contained in the surveyed sites and sensitivity is zero on all
surveyed sites outside it, diploid exposure is twice the mask size times one minus its mean
loss of sensitivity. This holds for an empty mask, when both sides are zero. -/
theorem effectiveExposure_eq_callable {S : Type*} {sites callable : Finset S}
    (hsub : callable ⊆ sites) (pass : S → unitInterval)
    (hoff : ∀ s ∈ sites, s ∉ callable → pass s = 0) :
    effectiveExposure sites pass =
      2 * callable.card * (1 - (residualFNR callable pass : ℝ)) := by
  rw [effectiveExposure_eq_two_mul_sum, ← Finset.sum_subset hsub (fun s hs hn => by
    simp [hoff s hs hn])]
  rcases callable.eq_empty_or_nonempty with rfl | hc
  · simp
  · have hn : (callable.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hc).ne'
    simp only [residualFNR, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
    ring

/-- Per-site, per-generation estimate for one diploid offspring, given site sensitivities.
Divide the candidate count `n`, corrected by `1 − fdr`, by effective exposure; return `none` at
zero exposure. `fdr` is a supplied false-discovery fraction, not the call probability on an
unmutated copy. -/
def estimate {S : Type*} (n : ℕ) (fdr : unitInterval) (sites : Finset S)
    (pass : S → unitInterval) : Option ℝ :=
  let e := effectiveExposure sites pass
  if 0 < e then some (n * (1 - (fdr : ℝ)) / e) else none

/-- The estimate returns `r` exactly when exposure is positive and `r` times that exposure
is the corrected candidate count `n (1 − fdr)`. -/
theorem estimate_eq_some_iff {S : Type*} (n : ℕ) (fdr : unitInterval) (sites : Finset S)
    (pass : S → unitInterval) (r : ℝ) :
    estimate n fdr sites pass = some r ↔
      0 < effectiveExposure sites pass ∧
        r * effectiveExposure sites pass = n * (1 - (fdr : ℝ)) := by
  by_cases he : 0 < effectiveExposure sites pass
  · simp only [estimate, he, ite_true, Option.some.injEq, true_and, div_eq_iff he.ne']
    exact eq_comm
  · simp [estimate, he]

/-- Let the callable mask be a nonempty subset of the surveyed sites, with sensitivity zero
on the surveyed sites outside it and mean loss `FNR < 1` on the mask. The estimate then returns
`n (1 − fdr) / (2 CG (1 − FNR))`, where `CG` is the mask size (Bergeron et al., Step 5). -/
theorem estimate_eq_callable {S : Type*} (n : ℕ) (fdr : unitInterval) {sites callable : Finset S}
    (hsub : callable ⊆ sites) (hc : callable.Nonempty) (pass : S → unitInterval)
    (hoff : ∀ s ∈ sites, s ∉ callable → pass s = 0) (hloss : residualFNR callable pass < 1) :
    estimate n fdr sites pass = some (n * (1 - (fdr : ℝ)) /
      (2 * callable.card * (1 - (residualFNR callable pass : ℝ)))) := by
  have hsize : 0 < (callable.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
  have hsens : 0 < 1 - (residualFNR callable pass : ℝ) := sub_pos.mpr hloss
  simp [estimate, effectiveExposure_eq_callable hsub pass hoff,
    mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hsize) hsens]

/-- Fraction of a nonempty inherited-heterozygote panel whose alternate-read fraction lies
outside `accepted`; an empty panel gives `none`. Count each site separately, even when balances
coincide. For offspring of opposite homozygous parents, this estimates the allelic-balance
filter's loss on new mutations only if their filter behavior is comparable. -/
def panelFailureFraction {S : Type*} (panel : Finset S) (balance : S → unitInterval)
    (accepted : Set unitInterval) : Option unitInterval := by
  classical
  exact if h : panel.Nonempty then
    some ⟨((panel.filter fun s => balance s ∉ accepted).card : ℝ) / panel.card,
      unitInterval.div_mem (by positivity) (by exact_mod_cast (Finset.card_pos.mpr h).le)
        (by exact_mod_cast Finset.card_filter_le panel _)⟩
  else none

end Domains.Biology.StatisticalGenetics.PedigreeSiteRate
