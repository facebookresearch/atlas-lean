/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Characteristics
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Tactic

/-!
# Population and mutation counts as sums of random characteristics

The living contribution ends at death. A mutation contributes from its
occurrence onward, provided it occurs strictly before death, and is weighted
by a test of the current size of the clone.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t : ℝ} {ω : Noise}

/-- The root contribution to the population at a nonnegative age. -/
@[expose] public noncomputable def living (a t : ℝ) (ω : Noise) : ℝ :=
  if t < lifetime a ω [] then 1 else 0

/-- The living contribution is admissible for any parameters. -/
public lemma isToll_living (a ν : ℝ) : IsToll a ν (living a) where
  measurable := Measurable.ite (measurableSet_lt measurable_fst (by unfold lifetime; fun_prop))
    measurable_const measurable_const
  nonneg _ _ := ite_nonneg zero_le_one le_rfl
  bound _ _ _ := le_trans (by unfold living; split <;> simp) (one_le_capacity ..)

/-- The population is jointly measurable in time and tree noise, including
the convention for an infinite set of living individuals. -/
public theorem measurable_popSize (a : ℝ) :
    Measurable fun x : ℝ × Noise ↦ popSize a x.2 x.1 := by
  refine measurable_ncard.comp (measurable_set_iff.mpr fun c ↦ measurableSet_setOfPred.mp ?_)
  change MeasurableSet {x : ℝ × Noise | IsAlive a x.2 x.1 c}
  have hb : Measurable (fun x : ℝ × Noise ↦ birthTime a x.2 c) :=
    (measurable_birthTime a c).comp measurable_snd
  simp only [IsAlive, Set.ofPred_and]
  exact ((measurableSet_isBorn c).preimage measurable_snd).inter
    ((measurableSet_le hb measurable_fst).inter (measurableSet_lt measurable_fst
      (hb.add (by unfold lifetime; fun_prop))))

/-- The root mutation count is jointly measurable in time and noise. -/
public theorem measurable_mutationCount (a ν : ℝ) :
    Measurable fun x : ℝ × Noise ↦ mutationCount a ν x.2 x.1 [] := by
  refine measurable_ncard.comp (measurable_set_iff.mpr fun i ↦ measurableSet_setOfPred.mp ?_)
  have hm : Measurable (fun x : ℝ × Noise ↦ mutationAge ν x.2 [] i) :=
    (measurable_age ν i).comp ((measurable_pi_apply ([] : Individual)).comp measurable_snd).snd.snd
  simp only [Set.ofPred_and, birthTime, zero_add]
  exact (measurableSet_lt hm (by unfold lifetime; fun_prop)).inter
    (measurableSet_le hm measurable_fst)

/-- The current population is finite at every time on a regular tree. -/
public lemma Regular.alive (hw : Regular a ν ω) (t : ℝ) :
    {c | IsAlive a ω t c}.Finite :=
  (hw.births t).subset fun _ h ↦ ⟨h.1, h.2.1⟩

/-- The sum of the living contributions is the population at every time on
a regular tree. -/
public theorem total_living (hw : Regular a ν ω) (t : ℝ) :
    total a (living a) t ω = popSize a ω t := by
  classical
  have he (c : Individual) : term a (living a) t ω c =
      if IsAlive a ω t c then 1 else 0 := by
    have hl : lifetime a (subtree c ω) [] = lifetime a ω c := rfl
    simp only [term, living, hl, sub_lt_iff_lt_add']
    by_cases hc : IsBorn ω c ∧ birthTime a ω c ≤ t
    · rw [ite_eq_left hc]
      apply if_congr _ rfl rfl
      simp [IsAlive, hc.1, hc.2]
    · have hd : ¬IsAlive a ω t c := fun h ↦ hc ⟨h.1, h.2.1⟩
      rw [ite_eq_right hc, ite_eq_right hd]
  rw [total, popSize, Set.ncard_eq_toFinset_card _ (hw.alive t),
    tsum_eq_sum (s := (hw.alive t).toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) (fun c hc ↦
      (he c).trans (ite_eq_left ((Set.Finite.mem_toFinset _).mp hc)))]
    simp
  · intro c hc
    rw [he]
    exact ite_eq_right (fun h ↦ hc ((Set.Finite.mem_toFinset _).mpr h))

/-- Root marks retained by a test of the current population. -/
@[expose] public noncomputable def markToll (a ν : ℝ) (H : ℕ → Prop) (t : ℝ) (ω : Noise) :
    ℝ := by
  classical
  exact if H (popSize a ω t) then (mutationCount a ν ω t [] : ℝ) else 0

/-- On a regular tree the capacity is one plus the finite number of root marks
strictly preceding the end of the root lifetime. -/
public lemma capacity_eq (hw : Regular a ν ω) : capacity a ν ω =
    1 + ({i | mutationAge ν ω [] i < lifetime a ω []}.ncard : ℝ) := by
  rw [capacity, Set.ncard_eq_toFinset_card _ (hw.marks []),
    tsum_eq_sum (s := (hw.marks []).toFinset)]
  · congr 1
    trans ∑ _ ∈ (hw.marks []).toFinset, (1 : ℝ)
    · exact Finset.sum_congr rfl fun _ hi ↦ ite_eq_left ((Set.Finite.mem_toFinset _).mp hi)
    · simp
  · intro i hi
    exact ite_eq_right (fun h ↦ hi ((Set.Finite.mem_toFinset _).mpr h))

/-- Any population test gives an admissible contribution of root marks. -/
public theorem isToll_markToll (a ν : ℝ) (H : ℕ → Prop) : IsToll a ν (markToll a ν H) where
  measurable := by
    classical
    exact Measurable.ite ((Measurable.of_discrete.comp (measurable_popSize a) (g := H)).setOf)
      (Measurable.of_discrete.comp (measurable_mutationCount a ν)) measurable_const
  nonneg t ω := by unfold markToll; split <;> positivity
  bound t ω hw := by
    rw [capacity_eq hw, markToll]
    split
    · exact le_add_of_nonneg_of_le zero_le_one (Nat.cast_le.mpr
        (Set.ncard_le_ncard (fun i hi ↦ hi.1) (hw.marks [])))
    · positivity

private lemma count_before_birth (hν : 0 < ν) (a : ℝ) (c : Individual)
    (hc : t < birthTime a ω c) : mutationCount a ν ω t c = 0 := by
  have h (i : ℕ) : ¬birthTime a ω c + mutationAge ν ω c i ≤ t :=
    not_le.mpr (hc.trans_le (le_add_of_nonneg_right (age_nonneg hν (ω c).2.2 i)))
  simp [mutationCount, h]

/-- For positive mutation rate, the tree sum for any test of clone size
recovers the finite sum of the corresponding mutation counts on regular trees. -/
public theorem total_markToll (hw : Regular a ν ω) (hν : 0 < ν) (t : ℝ) (H : ℕ → Prop) :
    total a (markToll a ν H) t ω =
      ((∑ᶠ (c : Individual) (_ : IsBorn ω c ∧ H (cloneSize a ω t c)),
        mutationCount a ν ω t c : ℕ) : ℝ) := by
  classical
  let s := (hw.births t).toFinset
  have hs (c) : c ∈ s ↔ IsBorn ω c ∧ birthTime a ω c ≤ t := Set.Finite.mem_toFinset _
  rw [total_eq_sum a t _ ω s (fun c hc hct ↦ (hs c).mpr ⟨hc, hct⟩),
    finsum_eq_sum_of_support_subset _ (s := s), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hb, ht⟩ := (hs c).mp hc
    rw [term, ite_eq_left ⟨hb, ht⟩, markToll, finsum_eq_if, mutationCount_eq_subtree a ν t ω c,
      cloneSize_eq_popSize hb]
    simp [hb]
  · intro c hc
    apply (hs c).mpr
    simp only [Function.mem_support, finsum_eq_if] at hc
    split at hc
    · rename_i h
      exact ⟨h.1, le_of_not_gt fun hlt ↦ hc (count_before_birth hν a c hlt)⟩
    · contradiction

/-- A contribution constant on some half-open interval to the right of
each age, including the initial point, on every regular tree. -/
@[expose] public def RightStep (a ν : ℝ) (χ : ℝ → Noise → ℝ) : Prop :=
  ∀ t ω, Regular a ν ω → ∀ᶠ s in 𝓝[≥] t, χ s ω = χ t ω

private lemma threshold (t b : ℝ) : ∀ᶠ s in 𝓝[≥] t, (s < b ↔ t < b) := by
  by_cases h : t < b
  · exact ((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hs ↦ iff_of_true hs h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (not_lt.mpr ((not_lt.mp h).trans hs)) h

/-- The living contribution is constant just to the right of every age. -/
public theorem rightStep_living (a ν : ℝ) : RightStep a ν (living a) := by
  intro t ω _
  filter_upwards [threshold t (lifetime a ω [])] with s hs
  simp [living, hs]

/-- Population size is right locally constant at every time on a regular tree. -/
public theorem Regular.popSize_right (hw : Regular a ν ω) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, popSize a ω s = popSize a ω t := by
  have hb : ∀ᶠ s in 𝓝[≥] t, ∀ c ∈ {c | IsBorn ω c ∧ birthTime a ω c ≤ t + 1},
      (IsAlive a ω s c ↔ IsAlive a ω t c) := by
    refine (eventually_all_finite (hw.births _)).mpr fun c _ ↦ ?_
    filter_upwards [threshold t (birthTime a ω c),
      threshold t (birthTime a ω c + lifetime a ω c)] with s hs hd
    simp only [IsAlive, ← not_lt, hs, hd]
  filter_upwards [hb, (gt_mem_nhds (show t < t + 1 by linarith)).filter_mono
    nhdsWithin_le_nhds] with s h hs
  unfold popSize
  congr 1
  ext c
  exact ⟨fun hc ↦ (h c ⟨hc.1, hc.2.1.trans (le_of_lt hs)⟩).mp hc,
    fun hc ↦ (h c ⟨hc.1, hc.2.1.trans (by linarith)⟩).mpr hc⟩

/-- At every age the marks retained by any population test are right locally
constant on regular trees. -/
public theorem rightStep_markToll (a ν : ℝ) (H : ℕ → Prop) : RightStep a ν (markToll a ν H) := by
  intro t ω hw
  have hb : ∀ᶠ s in 𝓝[≥] t, ∀ i ∈ {i | mutationAge ν ω [] i < lifetime a ω []},
      (mutationAge ν ω [] i ≤ s ↔ mutationAge ν ω [] i ≤ t) := by
    refine (eventually_all_finite (hw.marks [])).mpr fun i _ ↦ ?_
    filter_upwards [threshold t (mutationAge ν ω [] i)] with s hs
    exact le_iff_le_iff_lt_iff_lt.mpr hs
  filter_upwards [hw.popSize_right t, hb] with s hp hs
  have hm : mutationCount a ν ω s [] = mutationCount a ν ω t [] := by
    simp only [mutationCount, birthTime, zero_add]
    congr 1
    ext i
    exact and_congr_right (hs i)
  rw [markToll, markToll, hp, hm]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
