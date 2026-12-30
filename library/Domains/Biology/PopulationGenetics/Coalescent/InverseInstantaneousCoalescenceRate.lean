/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Survival.CountingProcess
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Inverse instantaneous coalescence rate of a pairwise coalescence time

Strict survival, its endpoint, and IICR for a nonnegative probability law on `ℝ` with a
measurable Lebesgue density. The main theorem identifies the hazard density, reciprocal IICR,
its infinite and undefined cases, and invariance under changes of density on a null set.

The cited papers give the survival-to-density ratio and its hazard interpretation. The endpoint
equivalence, the infinite and undefined cases under the conventions above, and almost-everywhere
invariance under changing density representatives are derived here.

Sources: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and
implications for demographic inference under linked selection", Genetics (2022), definition
and Equation 2, https://doi.org/10.1093/genetics/iyac008; O. Mazet, W. Rodríguez, S. Grusea,
S. Boitard and L. Chikhi, "On the importance of being structured: instantaneous coalescence
rates and human evolution--lessons for ancestral population size inference?", Heredity 116
(2016), 362–371, Equations 5 and 9, https://doi.org/10.1038/hdy.2015.104.
-/

@[expose] public section

namespace WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

/-- Strict survival probability `Pr(T₂ > t)` for the coalescence-time law `F`. -/
noncomputable def survival (F : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  F (Ioi t)

/-- The supremum of nonnegative times with positive survival, allowing infinite support. -/
noncomputable def survivalEndpoint (F : Measure ℝ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 ≤ t ∧ 0 < survival F t}, ENNReal.ofReal t.val

/-- The IICR at time `t`: `some (survival F t / f t)`, the strict survival `F (t, ∞)` divided
by the density value `f t` in `[0, ∞]` (so `∞` where `f t = 0`), when `0 ≤ t` and the survival
is positive; `none` (undefined) otherwise. -/
noncomputable def iicr (F : Measure ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : Option ℝ≥0∞ :=
  if 0 ≤ t ∧ 0 < survival F t then some (survival F t / f t) else none

private lemma survival_pos_later (F : Measure ℝ) (t : ℝ) (ht : 0 < survival F t) :
    ∃ s : ℝ, t < s ∧ 0 < survival F s := by
  classical
  by_contra! h
  have hcover : Ioi t = ⋃ (q : ℚ) (_ : t < (q : ℝ)), Ioi (q : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, htq, hqx⟩ := exists_rat_btwn hx
      exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨htq, hqx⟩⟩
    · intro hx
      obtain ⟨q, hx⟩ := mem_iUnion.1 hx
      obtain ⟨htq, hqx⟩ := mem_iUnion.1 hx
      exact lt_trans htq hqx
  have hz : survival F t = 0 := by
    unfold survival
    rw [hcover]
    exact measure_iUnion_null fun q => measure_iUnion_null fun hq =>
      le_antisymm (h (q : ℝ) hq) bot_le
  exact (ne_of_gt ht) hz

private lemma below_endpoint_iff (F : Measure ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal t < survivalEndpoint F ↔ 0 < survival F t := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hts⟩ := lt_iSup_iff.1 h
    have hts' : t < s := by
      by_contra! hle
      exact (not_le_of_gt hts) (ENNReal.ofReal_le_ofReal hle)
    exact lt_of_lt_of_le hs.2 (measure_mono (Ioi_subset_Ioi hts'.le))
  · intro h
    obtain ⟨s, hts, hs⟩ := survival_pos_later F t h
    exact lt_iSup_iff.2 ⟨⟨s, ht.trans hts.le, hs⟩,
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht hts)).2 hts⟩

/-- **Inverse instantaneous coalescence rate of a pairwise coalescence time.** Let $T_2$ be a
nonnegative, almost surely finite coalescence time for a sample of two genes whose law $F$ is
absolutely continuous, with a measurable Lebesgue density $f$ taking values in $[0,\infty]$,
survival function $R(t)=\Pr(T_2>t)$ and $t_*=\sup\{t\ge 0:R(t)>0\}$, possibly $+\infty$. Then
$F([t,\infty))=R(t)$ for every $t$, the hazard measure of $F$ has Lebesgue density $h(t)=f(t)/R(t)$,
and for $t\ge 0$, $t<t_*$ if and only if $R(t)>0$. For $0\le t<t_*$, the **inverse instantaneous
coalescence rate** (IICR) equals the reciprocal of the hazard rate:

$$\mathrm{IICR}(t)=\frac{R(t)}{f(t)}=h(t)^{-1}.$$

For $t\ge 0$, the IICR is $+\infty$ when $f(t)=0$ and $R(t)>0$, and it is undefined exactly when
$R(t)=0$. Two measurable densities of $F$ give IICRs that agree Lebesgue-almost everywhere.

No separate support assumption `F (Iio 0) = 0` is needed: having a Lebesgue density `f` already
makes `F` atomless, and all conclusions hold for any probability measure `F` on `ℝ` with density
`f`.

Source: S. Boitard, A. Arredondo, L. Chikhi, and O. Mazet, "Heterogeneity in effective size across
the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for
demographic inference under linked selection", Genetics (2022), definition of the IICR and Equation
2, <https://doi.org/10.1093/genetics/iyac008> (PMC8893248).

Source: O. Mazet, W. Rodríguez, S. Grusea, S. Boitard, and L. Chikhi, "On the importance of being
structured: instantaneous coalescence rates and human evolution--lessons for ancestral population
size inference?", Heredity 116 (2016), 362–371, Equations 5 and 9,
<https://doi.org/10.1038/hdy.2015.104>. -/
public theorem iicr_eq_reciprocal_hazard (F : Measure ℝ) [IsProbabilityMeasure F]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hdensity : volume.withDensity f = F) :
    (∀ t : ℝ, F (Ici t) = survival F t) ∧
    (hazardMeasure F = volume.withDensity (fun t => f t / survival F t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      (ENNReal.ofReal t < survivalEndpoint F ↔ 0 < survival F t)) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < survivalEndpoint F →
      iicr F f t = some (survival F t / f t) ∧
      iicr F f t = some ((f t / survival F t)⁻¹)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < survival F t → f t = 0 → iicr F f t = some ∞) ∧
    (∀ t : ℝ, 0 ≤ t → (iicr F f t = none ↔ survival F t = 0)) ∧
    (∀ g : ℝ → ℝ≥0∞, Measurable g → volume.withDensity g = F →
      iicr F f =ᵐ[volume] iicr F g)
    := by
  have htail : ∀ t : ℝ, F (Ici t) = survival F t := by
    have : NullSingletonClass F := hdensity ▸ nullSingletonClass_withDensity f
    intro t
    exact (measure_congr Ioi_ae_eq_Ici).symm
  have hend := below_endpoint_iff F
  refine ⟨htail, ?_, hend, ?_, ?_, ?_, ?_⟩
  · rw [← hdensity, hazardMeasure_withDensity hf]
    congr 1
    funext t
    rw [hdensity, htail t, div_eq_mul_inv]
  · intro t ht hlt
    have hpos := (hend t ht).1 hlt
    have hiicr : iicr F f t = some (survival F t / f t) := by
      simp [iicr, ht, hpos]
    refine ⟨hiicr, ?_⟩
    have hfinite : survival F t ≠ ∞ := measure_ne_top F (Ioi t)
    rw [hiicr, ENNReal.inv_div (Or.inl hfinite) (Or.inl (ne_of_gt hpos))]
  · intro t ht hpos hz
    simp [iicr, ht, hpos, hz, ENNReal.div_zero (ne_of_gt hpos)]
  · intro t ht
    simp [iicr, ht, not_lt]
  · intro g hg hgdensity
    have hfg : f =ᵐ[volume] g :=
      (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).1
        (hdensity.trans hgdensity.symm)
    filter_upwards [hfg] with t ht
    simp only [iicr, ht]

end WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted

