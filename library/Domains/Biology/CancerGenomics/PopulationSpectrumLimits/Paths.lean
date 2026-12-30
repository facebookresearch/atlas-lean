/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Tree
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Population paths

Local finiteness yields a right-constant interval at each time for the living
population. On such paths the sum of living-root indicators is the population.
For positive lifetime and discount rates the indicator has coefficient one.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a r : ℝ} {u : PMF ℕ} {ω : Noise}

private theorem measurable_born (v : Individual) : MeasurableSet {w | IsBorn w v} := by
  induction v with
  | nil => simp [IsBorn]
  | cons k v ih =>
    exact ih.inter (measurableSet_lt (measurable_const (a := k))
      (show Measurable (fun w ↦ offspring w v) by unfold offspring; fun_prop))

private theorem measurable_birth (a : ℝ) (v : Individual) :
    Measurable (fun w ↦ birthTime a w v) := by
  induction v with
  | nil => simp [birthTime]
  | cons k v ih =>
    simp only [birthTime]
    exact ih.add (show Measurable (fun w ↦ lifetime a w v) by unfold lifetime; fun_prop)

/-- At any fixed label the event of being alive is measurable in time and noise. -/
public theorem measurable_alive (a : ℝ) (v : Individual) :
    MeasurableSet {p : ℝ × Noise | IsAlive a p.2 p.1 v} := by
  have hb : Measurable (fun p : ℝ × Noise ↦ birthTime a p.2 v) :=
    (measurable_birth a v).comp measurable_snd
  have hl : Measurable (fun p : ℝ × Noise ↦ lifetime a p.2 v) := by unfold lifetime; fun_prop
  exact ((measurable_born v).preimage measurable_snd).inter
    ((measurableSet_le hb measurable_fst).inter (measurableSet_lt measurable_fst (hb.add hl)))

/-- Population size is jointly measurable in time and noise, using
`measurable_ncard` also on paths with infinitely many living labels. -/
public theorem measurable_population (a : ℝ) :
    Measurable (fun p : ℝ × Noise ↦ popSize a p.2 p.1) := by
  exact measurable_ncard.comp (measurable_set_iff.mpr fun v ↦
    measurableSet_setOfPred.mp (measurable_alive a v))

/-- A threshold comparison with a fixed lower endpoint is constant just to the
right of any real time, including at equality. -/
public theorem threshold_right (s b : ℝ) : ∀ᶠ t in 𝓝[≥] s, b ≤ t ↔ b ≤ s := by
  rcases le_or_gt b s with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iff_of_true (h.trans ht) h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t ht
    exact iff_of_false (not_le.mpr ht) h.not_ge

/-- On each locally finite path the population size stays constant on some
right neighborhood of every time. -/
public theorem population_right (h : LocalBirths a ω) (s : ℝ) :
    ∀ᶠ t in 𝓝[≥] s, popSize a ω t = popSize a ω s := by
  have he : ∀ᶠ t in 𝓝[≥] s, ∀ v ∈ {v | IsBorn ω v ∧ birthTime a ω v ≤ s + 1},
      IsAlive a ω t v ↔ IsAlive a ω s v := by
    refine (eventually_all_finite (h (s + 1))).mpr fun v _ ↦ ?_
    filter_upwards [threshold_right s (birthTime a ω v),
      threshold_right s (birthTime a ω v + lifetime a ω v)] with t hb hd
    simp only [IsAlive, hb, ← not_le, hd]
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one s))] with t ht hts
  unfold popSize
  congr 1
  ext v
  exact ⟨fun hv ↦ (ht v ⟨hv.1, hv.2.1.trans (le_of_lt hts)⟩).mp hv,
    fun hv ↦ (ht v ⟨hv.1, hv.2.1.trans (lt_add_one _).le⟩).mpr hv⟩

/-- The indicator that the root is alive at its observation age, with bound one. -/
@[expose] public def living (a : ℝ) (u : PMF ℕ) : Characteristic u where
  value s w := if 0 ≤ s ∧ s < lifetime a w [] then 1 else 0
  bound _ := 1
  measurable := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (show Measurable (fun p : ℝ × Noise ↦ lifetime a p.2 [])
        by unfold lifetime; fun_prop))
  before s hs w := by simp [hs.not_ge]
  dominated s w := by split <;> norm_num
  square := memLp_const _

private theorem living_step (a : ℝ) (u : PMF ℕ) : (living a u).RightStep := by
  filter_upwards with w s
  filter_upwards [threshold_right s 0, threshold_right s (lifetime a w [])] with t ht hd
  simp only [living, ht, ← not_le, hd]

/-- With positive lifetime and discount rates the living indicator has
coefficient one by the exponential tail `expMeasure_real_Ioi_of_nonneg`. -/
public theorem coefficient_living (ha : 0 < a) (hr : 0 < r) (u : PMF ℕ) :
    coefficient a r (living a u).profile = 1 := by
  let := isProbabilityMeasure_expMeasure ha
  have hp : MeasurePreserving (fun w ↦ lifetime a w []) (noiseLaw u) (expMeasure a) :=
    measurePreserving_fst.comp (reproduction_preserves ha u)
  have he (s : ℝ) (hs : 0 < s) : (living a u).profile s = exp (-(a * s)) := by
    have heq : (living a u).value s =
        ((fun w ↦ lifetime a w []) ⁻¹' Set.Ioi s).indicator (1 : Noise → ℝ) := by
      funext w
      simp [living, Set.indicator, hs.le]
    rw [Characteristic.profile, heq, integral_indicator_one (hp.measurable measurableSet_Ioi),
      hp.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
      expMeasure_real_Ioi_of_nonneg ha hs.le]
  have hi : (∫ s in Set.Ioi 0, exp (-r * s) * (living a u).profile s) =
      ∫ s in Set.Ioi 0, exp (-(a + r) * s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [he s hs, ← exp_add, show -r * s + -(a * s) = -(a + r) * s by ring]
  rw [coefficient, hi, integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos ha hr)),
    mul_zero, exp_zero]
  field_simp

/-- On a path with locally finite births the total living indicator is the
population at every real time. -/
public theorem living_total (h : LocalBirths a ω) (u : PMF ℕ) (t : ℝ) :
    (living a u).total a t ω = popSize a ω t := by
  classical
  let S := (h t).toFinset
  have he : {v | IsAlive a ω t v} = ↑(S.filter fun v ↦ IsAlive a ω t v) := by
    ext v
    exact ⟨fun hv ↦ Finset.mem_filter.mpr ⟨(h t).mem_toFinset.mpr ⟨hv.1, hv.2.1⟩, hv⟩,
      fun hv ↦ (Finset.mem_filter.mp hv).2⟩
  rw [Characteristic.total_eq _ h, popSize, he, Set.ncard_coe_finset, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro v hv
  have hb := (h t).mem_toFinset.mp hv
  simp [living, IsAlive, hb.1, hb.2, sub_nonneg.mpr hb.2, lifetime, below, sub_lt_iff_lt_add']

/-- For positive lifetime rate, mean above one and square integrable offspring,
the normalized population tends almost surely to the generation limit through
all real times. This identifies the population's `limUnder` on those paths. -/
public theorem population_limit (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ exp (-(growthRate a u * t)) * popSize a ω t)
      atTop (𝓝 (generationLimit a (growthRate a u) ω)) ∧
      martingaleLimit a u ω = generationLimit a (growthRate a u) ω := by
  have hr : 0 < growthRate a u := mul_pos ha (sub_pos.mpr hm)
  filter_upwards [local_births ha hm hk, (living a u).real_limit ha hm hk (living_step a u)]
    with w hf hl
  simp_rw [living_total hf, coefficient_living ha hr, one_mul] at hl
  exact ⟨hl, hl.limUnder_eq⟩

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
