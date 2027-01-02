/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.MarkTotals

/-!
# Population after a root arrival

Write the population in coordinates consisting of the root lifetime, count,
and potential child trees. Translating the lifetime under the pre-death test
translates the entire population path after the arrival. The density contributes
the exponential tail factor.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a ν s v : ℝ}

/-- Translation of the positive half-line past a nonnegative threshold,
for real integrands, by `integral_add_left_eq_self` with the Bochner convention. -/
public theorem translate_after (hv : 0 ≤ v) (f : ℝ → ℝ) :
    (∫ x in Set.Ioi 0, if v < x then f x else 0) = ∫ y in Set.Ioi 0, f (v + y) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ v]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : 0 < y
  · simp [Set.indicator, h, add_pos_of_nonneg_of_pos hv h]
  · simp [Set.indicator, h]

private abbrev Rest := ℕ × (ℕ → Noise)

private def present (a s x : ℝ) (p : Rest) (d : Individual) : Prop :=
  List.reverseRecOn (motive := fun _ ↦ Prop) d (0 ≤ s ∧ s < x)
    (fun w i _ ↦ i < p.1 ∧ IsAlive a (p.2 i) (s - x) w)

private theorem present_eq (a s : ℝ) (ω : Noise) (d : Individual) :
    present a s (lifetime a ω []) (offspring ω [], fun i ↦ below [i] ω) d ↔ IsAlive a ω s d := by
  induction d using List.reverseRecOn with
  | nil => simp [present, IsAlive, IsBorn, birthTime]
  | append_singleton w i _ =>
    obtain ⟨hb, ht⟩ := append_data a ω [i] w
    simp only [present, List.reverseRecOn_concat, IsAlive, hb, ht, IsBorn, true_and,
      birthTime, zero_add, lifetime, below, and_assoc, add_assoc, le_sub_iff_add_le',
      sub_lt_iff_lt_add']

private def outcome (a s : ℝ) (H : Set ℕ) (p : ℝ × Rest) : ℝ :=
  H.indicator 1 {d | present a s p.1 p.2 d}.ncard

private theorem outcome_measurable (a s : ℝ) (H : Set ℕ) : Measurable (outcome a s H) := by
  have hm : Measurable (fun p : ℝ × Rest ↦ {d | present a s p.1 p.2 d}) := by
    refine measurable_set_iff.mpr fun d ↦ measurableSet_setOfPred.mp ?_
    induction d using List.reverseRecOn with
    | nil =>
      simp only [Set.mem_ofPred_eq, present, List.reverseRecOn_nil]
      by_cases h : 0 ≤ s
      · simp only [h, true_and]
        exact measurableSet_lt measurable_const measurable_fst
      · simp [h]
    | append_singleton w i _ =>
      simp only [Set.mem_ofPred_eq, present, List.reverseRecOn_concat]
      exact (measurableSet_lt measurable_const measurable_snd.fst).inter
        ((measurable_alive a w).preimage (show Measurable (fun p : ℝ × Rest ↦
          (s - p.1, p.2.2 i)) by fun_prop))
  exact measurable_from_nat.comp (measurable_ncard.comp hm)

private theorem outcome_bound (a s : ℝ) (H : Set ℕ) (p : ℝ × Rest) :
    ‖outcome a s H p‖ ≤ 1 := by
  classical
  unfold outcome
  rw [Set.indicator_apply]
  split <;> simp

private theorem outcome_shift (a : ℝ) {s v : ℝ} (hv : 0 ≤ v) (hs : v ≤ s)
    (H : Set ℕ) (x : ℝ) (p : Rest) :
    outcome a s H (v + x, p) = outcome a (s - v) H (x, p) := by
  have he : {d | present a s (v + x) p d} = {d | present a (s - v) x p d} := by
    ext d
    induction d using List.reverseRecOn with
    | nil => simp [present, hv.trans hs, sub_nonneg.mpr hs, sub_lt_iff_lt_add']
    | append_singleton w i _ => simp [present, sub_sub]
  unfold outcome
  rw [he]

/-- Probability that the population at a real time belongs to a specified
set of sizes, without conditioning on survival. -/
@[expose] public def sizeEvent (a : ℝ) (u : PMF ℕ) (H : Set ℕ) (s : ℝ) :=
  (noiseLaw u).real {ω | popSize a ω s ∈ H}

private theorem branch_law (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ (lifetime a ω [], offspring ω [], fun i ↦ below [i] ω))
      (noiseLaw u) ((expMeasure a).prod (u.toMeasure.prod (forestLaw u))) := by
  let := isProbabilityMeasure_expMeasure ha
  exact (measurePreserving_prodAssoc _ _ _).comp (split_preserves ha u)

private theorem outcome_integral (ha : 0 < a) (u : PMF ℕ) (H : Set ℕ) (s : ℝ) :
    (∫ p, outcome a s H p ∂(expMeasure a).prod (u.toMeasure.prod (forestLaw u))) =
      sizeEvent a u H s := by
  rw [← (branch_law ha u).hasLaw.integral_comp (outcome_measurable a s H).aestronglyMeasurable]
  have he : Measurable (fun w ↦ popSize a w s) :=
    (measurable_population a).comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {ω | popSize a ω s ∈ H} := (Set.to_countable H).measurableSet.preimage he
  rw [sizeEvent, ← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with w
  classical
  simp [outcome, present_eq, Set.indicator, popSize]
  rfl

private theorem after_integral (ha : 0 < a) (hv : 0 ≤ v) (hs : v ≤ s)
    (u : PMF ℕ) (H : Set ℕ) :
    (∫ p : ℝ × Rest, (if v < p.1 then outcome a s H p else 0)
      ∂(expMeasure a).prod (u.toMeasure.prod (forestLaw u))) =
      exp (-(a * v)) * sizeEvent a u H (s - v) := by
  let := isProbabilityMeasure_expMeasure ha
  let μ := u.toMeasure.prod (forestLaw u)
  have hi : Integrable (fun p : ℝ × Rest ↦ if v < p.1 then outcome a s H p else 0)
      ((expMeasure a).prod μ) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
      (measurableSet_lt measurable_const measurable_fst) (outcome_measurable a s H)
      measurable_const)) 1
    filter_upwards with p
    split
    · exact outcome_bound ..
    · simp
  have hj : Integrable (outcome a (s - v) H) ((expMeasure a).prod μ) :=
    Integrable.of_bound (outcome_measurable ..).aestronglyMeasurable 1
      (ae_of_all _ (outcome_bound a (s - v) H))
  rw [← outcome_integral ha, integral_prod_symm _ hi, integral_prod_symm _ hj,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [integral_expMeasure_eq_setIntegral ha, integral_expMeasure_eq_setIntegral ha]
  simp_rw [mul_ite, mul_zero]
  rw [translate_after hv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [outcome_shift a hv hs, mul_add, neg_add, exp_add]
  ring

/-- The indicator that the indexed root arrival occurs strictly before death
and by age `s`, and that the population size at age `s` belongs to `H`. -/
@[expose] public def oneMark (a ν : ℝ) (H : Set ℕ) (n : ℕ) (s : ℝ) (ω : Noise) : ℝ :=
  if mutationAge ν ω [] n ≤ s ∧ mutationAge ν ω [] n < lifetime a ω []
    then H.indicator 1 (popSize a ω s) else 0

/-- At positive rates, the mean contribution of an indexed arrival at any
observation time is obtained by integrating the exponential survival factor
times the population event at the residual time over arrivals by that time. -/
public theorem oneMark_integral (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ)
    (H : Set ℕ) (n : ℕ) (s : ℝ) :
    (∫ ω, oneMark a ν H n s ω ∂noiseLaw u) =
      ∫ v, if arrival ν n v ≤ s then exp (-(a * arrival ν n v)) *
        sizeEvent a u H (s - arrival ν n v) else 0 ∂gapLaw := by
  let := isProbabilityMeasure_expMeasure ha
  let μ := (expMeasure a).prod (u.toMeasure.prod (forestLaw u))
  have hp : MeasurePreserving (fun ω : Noise ↦ ((ω []).2.2, lifetime a ω [], offspring ω [],
      fun i ↦ below [i] ω)) (noiseLaw u) (gapLaw.prod μ) :=
    ((MeasurePreserving.id gapLaw).prod (measurePreserving_prodAssoc _ _ _)).comp
      (clocks_forest ha u)
  let F (z : (ℕ → unitInterval) × ℝ × Rest) :=
    if arrival ν n z.1 ≤ s ∧ arrival ν n z.1 < z.2.1 then outcome a s H z.2 else 0
  have hi : Integrable F (gapLaw.prod μ) := by
    have hm := (measurable_arrival ν n).comp
      (show Measurable (fun z : (ℕ → unitInterval) × ℝ × Rest ↦ z.1) by fun_prop)
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
      ((measurableSet_le hm measurable_const).inter (measurableSet_lt hm measurable_snd.fst))
      ((outcome_measurable a s H).comp measurable_snd) measurable_const)) 1
    filter_upwards with z
    dsimp only [Function.comp_apply]
    split
    · exact outcome_bound ..
    · simp
  refine Eq.trans ?_ ((hp.hasLaw.integral_comp hi.aestronglyMeasurable).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    simp [F, oneMark, outcome, present_eq, popSize, mutationAge, arrival]
    rfl
  · rw [integral_prod F hi]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : arrival ν n v ≤ s
    · simp only [F, h, true_and, ↓reduceIte]
      exact after_integral ha (arrival_nonneg hν n v) h u H
    · simp [F, h]

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
