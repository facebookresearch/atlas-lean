/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypeBirthDeath
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Random immigration schedules

Keep the wild tree and the mutation clock together. Index the independent clone forest by
retaining the zeroth tree of each noise row. Infinite start times represent missing roots.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath

open BirthDeathTumourTree hiding Noise noiseLaw

namespace Forest

/-- The wild forest and the mutation clock, without the clone coordinates. -/
public abbrev Environment := BirthDeathTumourTree.Noise × (ℕ → I)

/-- Joint law of the wild forest and the independent uniform clock coordinates. -/
@[expose] public def environmentLaw : Measure Environment :=
  (BirthDeathTumourTree.noiseLaw 0).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))

/-- The product of the wild forest and clock laws has total mass one. -/
public instance instIsProbabilityMeasureEnvironmentLaw : IsProbabilityMeasure environmentLaw := by
  unfold environmentLaw
  infer_instance

/-- Keep tree zero of every clone row, including the unused row zero. `mutantSize` uses
only rows one through the mutation count. -/
@[expose] public def rows (x : ℕ → BirthDeathTumourTree.Noise) : BirthDeathTumourTree.Noise :=
  fun c ↦ x c.1 (0, c.2)

/-- Birth times are measurable in the cell coordinates for any fixed rates and word. -/
public theorem measurable_birth (b d : ℝ) (i : ℕ) (p : List Bool) :
    Measurable fun w ↦ birthTime b d w i p := by
  induction p with
  | nil => simp only [birthTime]; exact measurable_const
  | cons a p ih =>
    simp only [birthTime]
    exact ih.add (by unfold lifetime; fun_prop)

/-- A birth flag is measurable for every founder count, pair of rates and word. -/
public theorem measurable_born (n : ℕ) (b d : ℝ) (i : ℕ) (p : List Bool) :
    Measurable fun w ↦ IsBorn n b d w i p := by
  induction p with
  | nil => simp only [IsBorn]; exact measurable_const
  | cons a p ih =>
    simp only [IsBorn]
    exact ih.and (by unfold Divides; fun_prop)

/-- Joint measurability of the living count, including its default for infinite populations. -/
public theorem measurable_size (n : ℕ) (b d : ℝ) :
    Measurable fun x : BirthDeathTumourTree.Noise × ℝ ↦ popSize n b d x.2 x.1 := by
  unfold popSize
  refine measurable_ncard.comp (measurable_set_iff.mpr fun c ↦ ?_)
  simp only [mem_ofPred_eq, IsAlive, BornBy]
  have hs : Measurable fun x : BirthDeathTumourTree.Noise × ℝ ↦ birthTime b d x.1 c.1 c.2 :=
    (measurable_birth b d c.1 c.2).comp measurable_fst
  exact (((measurable_born n b d c.1 c.2).comp measurable_fst).and
    (hs.le' measurable_snd)).and (measurable_snd.lt (hs.add (by unfold lifetime; fun_prop)))

/-- Cumulative mutation intensity through `t`, computed from the wild coordinate alone. -/
@[expose] public def intensity (n : ℕ) (b d ν : ℝ) (x : Environment) (t : ℝ) : ℝ :=
  ν * ∫ u in (0 : ℝ)..t, (popSize n b d u x.1 : ℝ)

/-- Clock arrival with index `i`, before the random time change. -/
@[expose] public def arrival (x : Environment) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, -Real.log (x.2 k : ℝ)

/-- Infimum of nonnegative rational times at which the cumulative intensity reaches or
exceeds arrival `i`. The result is `⊤` for index zero or an empty set of such times. -/
@[expose] public def schedule (n : ℕ) (b d ν : ℝ) (x : Environment) (i : ℕ) : ℝ≥0∞ :=
  ⨅ u : ℚ, if 0 < i ∧ 0 ≤ (u : ℝ) ∧ arrival x i ≤ intensity n b d ν x u then
    ENNReal.ofReal u else ⊤

/-- At each fixed nonnegative time, the cumulative mutation intensity is measurable in
the environment. -/
public theorem measurable_intensity (n : ℕ) (b d ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun x ↦ intensity n b d ν x t := by
  have hp : Measurable fun z : Environment × ℝ ↦ (popSize n b d z.2 z.1.1 : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_size n b d).comp (measurable_fst.fst.prodMk measurable_snd))
  simp only [intensity, intervalIntegral.integral_of_le ht]
  exact measurable_const.mul hp.stronglyMeasurable.integral_prod_right'.measurable

/-- The extended schedule is a measurable function of the wild and clock coordinates. -/
public theorem measurable_schedule (n : ℕ) (b d ν : ℝ) : Measurable (schedule n b d ν) := by
  apply Measurable.of_eval
  intro i
  unfold schedule
  refine Measurable.iInf fun u ↦ ?_
  by_cases hu : 0 ≤ (u : ℝ)
  · have ha : Measurable (fun x ↦ arrival x i) := by unfold arrival; fun_prop
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le ha (measurable_intensity n b d ν hu)))
  · simp [hu]

/-- If a positive clock index first crosses at `t ≥ 0`, the rational infimum is `t`. -/
public theorem schedule_eq {n i : ℕ} {b d ν t : ℝ} {x : Environment} (hi : 0 < i)
    (ht : 0 ≤ t) (h : ∀ u : ℝ, 0 ≤ u → (arrival x i ≤ intensity n b d ν x u ↔ t ≤ u)) :
    schedule n b d ν x i = ENNReal.ofReal t := by
  unfold schedule
  apply le_antisymm
  · by_contra! hn
    obtain ⟨v, _, hv, hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hn
    have htv : t < v := lt_of_not_ge fun he ↦ hv.not_ge (ENNReal.ofReal_le_ofReal he)
    obtain ⟨u, hu, huv⟩ := exists_rat_btwn htv
    apply hv'.not_ge
    apply iInf_le_of_le u
    have hu' := ht.trans hu.le
    rw [ite_eq_left ⟨hi, hu', (h u hu').mpr hu.le⟩]
    exact ENNReal.ofReal_le_ofReal huv.le
  · refine le_iInf fun u ↦ ?_
    split_ifs with hu
    · exact ENNReal.ofReal_le_ofReal ((h u hu.2.1).mp hu.2.2)
    · exact le_top

/-- If the clock never reaches an index, the corresponding root is inactive. -/
public theorem schedule_eq_top {n i : ℕ} {b d ν : ℝ} {x : Environment}
    (h : ∀ u : ℝ, 0 ≤ u → intensity n b d ν x u < arrival x i) :
    schedule n b d ν x i = ⊤ := by
  refine top_unique (le_iInf fun u ↦ ?_)
  rw [ite_eq_right fun hu ↦ (h u hu.2.1).not_ge hu.2.2]

/-- Keeping tree zero of each clone row gives precisely the product forest law. -/
public theorem rows_preserving : MeasurePreserving rows
    (Measure.infinitePi fun _ : ℕ ↦ BirthDeathTumourTree.noiseLaw 0)
    (BirthDeathTumourTree.noiseLaw 0) := by
  let j : Cell → ℕ × Cell := fun c ↦ (c.1, 0, c.2)
  have hj : Function.Injective j := by
    rintro ⟨i, p⟩ ⟨k, r⟩ h
    simpa [j] using h
  have hg : MeasurePreserving (fun w : ℕ × Cell → CellNoise ↦ fun c ↦ w (j c))
      (Measure.infinitePi fun _ : ℕ × Cell ↦ cellLaw 0) (BirthDeathTumourTree.noiseLaw 0) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ × Cell ↦ cellLaw 0) hj⟩
  exact hg.comp (f := (MeasurableEquiv.curry ℕ Cell CellNoise).symm)
    ⟨(MeasurableEquiv.curry ℕ Cell CellNoise).symm.measurable,
      Measure.infinitePi_map_curry_symm (fun _ : ℕ ↦ fun _ : Cell ↦ cellLaw 0)⟩

/-- A measurable event in the environment and flattened forest holds for the model if it
holds for almost every environment and then almost every independent forest. -/
public theorem ae_rows {E : Environment → BirthDeathTumourTree.Noise → Prop}
    (hm : Measurable (Function.uncurry E))
    (h : ∀ᵐ x ∂environmentLaw, ∀ᵐ w ∂BirthDeathTumourTree.noiseLaw 0, E x w) :
    ∀ᵐ ω ∂noiseLaw, E (ω.1, ω.2.1) (rows ω.2.2) := by
  have hp := (MeasurePreserving.id environmentLaw).prod rows_preserving
  have hq := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (BirthDeathTumourTree.noiseLaw 0)
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
      (Measure.infinitePi fun _ : ℕ ↦ BirthDeathTumourTree.noiseLaw 0))
  exact (hp.comp hq).quasiMeasurePreserving.ae (p := Function.uncurry E)
    ((Measure.ae_prod_iff_ae_ae hm.setOf).mpr h)

/-- Transfer a measurable sufficient event for a deterministic root schedule to the random
schedule of the model, assuming the event holds almost surely for almost every input schedule. -/
public theorem ae_schedule {n : ℕ} {b d ν : ℝ}
    {E : (ℕ → ℝ≥0∞) → BirthDeathTumourTree.Noise → Prop}
    (hm : Measurable (Function.uncurry E))
    (h : ∀ᵐ x ∂environmentLaw, ∀ᵐ w ∂BirthDeathTumourTree.noiseLaw 0, E (schedule n b d ν x) w) :
    ∀ᵐ ω ∂noiseLaw, E (schedule n b d ν (ω.1, ω.2.1)) (rows ω.2.2) := by
  apply ae_rows (E := fun x ↦ E (schedule n b d ν x)) _ h
  exact hm.comp (((measurable_schedule n b d ν).comp measurable_fst).prodMk measurable_snd)

end Forest

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath
