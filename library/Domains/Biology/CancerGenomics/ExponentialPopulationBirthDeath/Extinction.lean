/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Kendall
public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Interpolation
import Mathlib.Tactic

/-!
# Survival and extinction

A living individual has a living ancestor at each earlier nonnegative
time. Hence extinction is already detected at integer times. Local
finiteness is needed to relate this description to the totalized count.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a s t : ℝ} {u : PMF ℕ} {ω : Noise}

private lemma before_death (hs : 0 ≤ s) (c : Individual) (hb : IsBorn ω c)
    (hd : s < birthTime a ω c + lifetime a ω c) : ∃ e, IsAlive a ω s e := by
  induction c with
  | nil => exact ⟨[], hb, hs, hd⟩
  | cons k c ih =>
    by_cases h : birthTime a ω (k :: c) ≤ s
    · exact ⟨_, hb, h, hd⟩
    · exact ih hb.1 (lt_of_not_ge h)

/-- Once no individual is alive at a nonnegative time, no individual can be
alive at any later time, even when some lifetimes are zero. -/
public lemma stays_empty (hs : 0 ≤ s) (hst : s ≤ t) (h : ¬∃ c, IsAlive a ω s c) :
    ¬∃ c, IsAlive a ω t c := by
  rintro ⟨c, hc⟩
  exact h (before_death hs c hc.1 (hst.trans_lt hc.2.2))

private def emptyAt (a : ℝ) (n : ℕ) : Set Noise :=
  {ω | ¬∃ c, IsAlive a ω ((n : ℝ) + 1) c}

private lemma extinction_union (a : ℝ) :
    {ω | ¬Survives a ω} = ⋃ n, emptyAt a n := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · intro h
    change ¬∀ t, 0 < t → ∃ c, IsAlive a ω t c at h
    obtain ⟨t, ht⟩ := not_forall.mp h
    obtain ⟨ht, he⟩ := not_imp.mp ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, stays_empty ht.le (show t ≤ n + 1 by linarith) he⟩
  · rintro ⟨n, hn⟩ h
    exact hn (h _ (by positivity))

/-- Survival is measurable for any lifetime parameter. -/
public theorem measurableSet_survives (a : ℝ) : MeasurableSet {ω | Survives a ω} := by
  rw [← MeasurableSet.compl_iff, show {ω | Survives a ω}ᶜ = _ from extinction_union a]
  apply MeasurableSet.iUnion
  intro n
  change MeasurableSet {ω | ∃ c, IsAlive a ω ((n : ℝ) + 1) c}ᶜ
  apply MeasurableSet.compl
  refine measurableSet_setOfPred.mpr (Measurable.exists fun c ↦ measurableSet_setOfPred.mp ?_)
  simp only [IsAlive, Set.ofPred_and]
  exact (measurableSet_isBorn c).inter
    ((measurableSet_le (measurable_birthTime a c) measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_birthTime a c).add (by unfold lifetime; fun_prop))))

/-- For positive lifetime rate and a supercritical binary law, extinction
has probability equal to the ratio of the zero and two offspring masses. -/
public theorem extinction (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    (noiseLaw u).real {ω | ¬ Survives a ω} = (u 0).toReal / (u 2).toReal := by
  have hm : Monotone (emptyAt a) := by
    intro m n hmn ω hw
    exact stays_empty (by positivity) (by gcongr) hw
  have ht : Tendsto (fun n ↦ (noiseLaw u).real (emptyAt a n)) atTop
      (𝓝 ((noiseLaw u).real {ω | ¬Survives a ω})) := by
    rw [extinction_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  have hk := (MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt hd hdb).comp
    (tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right (a := (n : ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  rw [mul_div_mul_left _ _ ha.ne'] at hk
  apply tendsto_nhds_unique ht
  refine hk.congr' (Eventually.of_forall fun n ↦ ?_)
  change MathlibExt.Probability.LinearBirthDeath.prob _ _ _ 0 = _
  rw [← sizeProb_eq_kendall ha hu hlt (by positivity)]
  apply measureReal_congr
  filter_upwards [ae_regular ha one_pos hu] with ω hw
  change {c | IsAlive a ω (n + 1) c}.ncard = 0 ↔ ¬∃ c, IsAlive a ω (n + 1) c
  rw [← Nat.le_zero, ← not_lt, Set.ncard_pos (hw.alive _)]
  rfl

/-- On extinction the specified martingale limit is zero for any law and
lifetime rate. -/
public theorem limit_of_extinction (h : ¬Survives a ω) (u : PMF ℕ) :
    martingaleLimit a u ω = 0 := by
  obtain ⟨s, hs⟩ := not_forall.mp h
  obtain ⟨hs, he⟩ := not_imp.mp hs
  apply Tendsto.limUnder_eq
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop s] with t ht
  have hd := stays_empty hs.le ht he
  have hem : {c | IsAlive a ω t c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp hd)
  simp [popSize, hem]

/-- Almost surely the discounted population converges to the specified
martingale limit for positive lifetime rate and supercritical binary law.
That limit agrees with the integer-grid representative and is nonnegative. -/
public theorem population_limit (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    ∀ᵐ ω ∂noiseLaw u, martingaleLimit a u ω = gridLimit a u ω ∧ 0 ≤ martingaleLimit a u ω ∧
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * popSize a ω t) atTop
        (𝓝 (martingaleLimit a u ω)) := by
  filter_upwards [living_limit ha hu (growth_pos ha hu hlt), ae_regular ha one_pos hu]
    with ω h hw
  simp only [scaled, total_living hw] at h
  have he : martingaleLimit a u ω = gridLimit a u ω := h.limUnder_eq
  rw [he]
  exact ⟨rfl, le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun _ ↦ by positivity), h⟩

/-- The martingale limit is almost everywhere measurable under positive
lifetime rate and supercritical binary law. -/
public theorem aemeasurable_limit (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    AEMeasurable (martingaleLimit a u) (noiseLaw u) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun t ω ↦ exp (-(growthRate a u * t)) * popSize a ω t)
    (fun t ↦ Measurable.aemeasurable ?_) ((population_limit ha hu hlt).mono fun _ h ↦ h.2.2)
  exact measurable_const.mul (Measurable.of_discrete.comp
    ((measurable_popSize a).comp (measurable_const.prodMk measurable_id)))

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
