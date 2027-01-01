/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.Markov
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# The marked jump history of the birth–hybridization process

The number of lineages of the birth–hybridization process is a marked jump process on `ℕ`: an event
out of `k` lineages is a split of one of them or a merge of two, at exponential times of rate
`totalRate birthRate ν k`. This file builds the law of the history with
`ProbabilityTheory.MarkedJump.pathLaw` and derives from it the probabilistic clauses of the prior
that do not involve the network.

## Main definitions

* `countStep`: the number of lineages after an event.
* `markLaw`: the law of the next event out of `k` lineages.
* `historyLaw`: the law of the history started from `k` lineages.

## Main results

* `jumpLaw_facts`: the waiting time and the probabilities of a split and of a merge.
* `hasJumpLaws_historyLaw`, `HasJumpLaws.unique`: the history started from one lineage has the
  competing-clock transitions, which determine its law.
* `ae_historyLaw_tendsto`: almost surely the event times tend to infinity.
* `hasCountDynamics_historyLaw`: the lineage count is a continuous-time Markov chain with the
  birth–hybridization generator.
-/

@[expose] public section

namespace WantedExt.Biology.BirthHybridizationPriorWanted

open MeasureTheory ProbabilityTheory Filter Topology
open ProbabilityTheory.MarkedJump
open scoped ENNReal NNReal

/-! ### Lineage counts -/

/-- **Lineage count after an event.** The number of active lineages after an event, when there are
`k` before it. For a valid event it is `k + 1` after a split and `k - 1` after a merge. -/
def countStep (k : ℕ) : Event → ℕ
  | .inl i => (if i < k then k - 1 else k) + 2
  | .inr (i, j, _) =>
      (if i < (if j < k then k - 1 else k) then (if j < k then k - 1 else k) - 1
        else (if j < k then k - 1 else k)) + 1

theorem length_advance (s : GrowthState) (t : ℝ) (e : Event) :
    (advance s t e).active.length = countStep s.active.length e := by
  rcases e with i | ⟨i, j, γ⟩ <;> simp [advance, countStep, List.length_eraseIdx]

theorem length_grow (ω : History) (n : ℕ) :
    (grow ω n).active.length = chain countStep 1 ω n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow, length_advance, ih, chain]

theorem arrival_eq_jumpTime : arrival = jumpTime := rfl

theorem eventCount_eq_jumpCount : eventCount = jumpCount := rfl

theorem lineageCount_eq_path (ω : History) (t : ℝ) :
    lineageCount ω t = path countStep 1 ω t :=
  length_grow ω _

theorem one_le_countStep (k : ℕ) (e : Event) : 1 ≤ countStep k e := by
  rcases e with i | ⟨i, j, γ⟩ <;> simp only [countStep] <;> omega

theorem one_le_chain {k : ℕ} (hk : 1 ≤ k) (ω : History) (n : ℕ) : 1 ≤ chain countStep k ω n := by
  cases n with
  | zero => exact hk
  | succ n => exact one_le_countStep _ _

theorem countStep_inl {k i : ℕ} (h : i < k) (hk : 1 ≤ k) : countStep k (.inl i) = k + 1 := by
  simp only [countStep, h, ite_true]
  omega

theorem countStep_inr {k i j : ℕ} (hij : i < j) (hj : j < k) (γ : ℝ) :
    countStep k (.inr (i, j, γ)) = k - 1 := by
  have h : i < k - 1 := by omega
  simp only [countStep, hj, ite_true, h]
  omega

theorem measurable_countStep (k : ℕ) : Measurable (countStep k) := by
  refine measurable_fun_sum Measurable.of_discrete ?_
  have h : Measurable fun p : ℕ × ℕ × ℝ => (p.1, p.2.1) := by fun_prop
  exact (Measurable.of_discrete (f := fun q : ℕ × ℕ =>
    (if q.1 < (if q.2 < k then k - 1 else k) then (if q.2 < k then k - 1 else k) - 1
      else (if q.2 < k then k - 1 else k)) + 1)).comp h

/-! ### The law of the next event -/

/-- **Law of the next event.** For `1 ≤ k`, `0 < birthRate`, `0 ≤ ν` and a probability measure `η`,
the law of the event that ends the waiting time out of `k` active lineages, a probability measure:
with `r = totalRate birthRate ν k`, each split of a lineage at a position `i < k` has probability
`birthRate / r`, and each merge of the lineages at positions `i < j < k` has probability `ν / r`,
with an inheritance weight of law `η`. -/
noncomputable def markLaw (birthRate ν : ℝ) (η : Measure ℝ) (k : ℕ) : Measure Event :=
  (∑ i ∈ Finset.range k,
    ENNReal.ofReal (birthRate / totalRate birthRate ν k) • Measure.dirac (Sum.inl i : Event)) +
  ∑ i ∈ Finset.range k, ∑ j ∈ (Finset.range k).filter (fun j => i < j),
    ENNReal.ofReal (ν / totalRate birthRate ν k) •
      Measure.map (fun γ : ℝ => (Sum.inr (i, j, γ) : Event)) η

theorem jumpLaw_eq (birthRate ν : ℝ) (η : Measure ℝ) (k : ℕ) :
    jumpLaw birthRate ν η k =
      (expMeasure (totalRate birthRate ν k)).prod (markLaw birthRate ν η k) := rfl

private lemma measurable_merge (i j : ℕ) :
    Measurable fun γ : ℝ => (Sum.inr (i, j, γ) : Event) := by
  have h : Measurable fun γ : ℝ => (i, j, γ) := by fun_prop
  exact measurable_inr.comp h

private lemma lintegral_markLaw (birthRate ν : ℝ) (η : Measure ℝ) (k : ℕ) {G : Event → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ e, G e ∂markLaw birthRate ν η k =
      (∑ i ∈ Finset.range k, ENNReal.ofReal (birthRate / totalRate birthRate ν k) * G (.inl i)) +
      ∑ i ∈ Finset.range k, ∑ j ∈ (Finset.range k).filter (fun j => i < j),
        ENNReal.ofReal (ν / totalRate birthRate ν k) * ∫⁻ γ, G (.inr (i, j, γ)) ∂η := by
  simp only [markLaw, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    lintegral_dirac' _ hG, lintegral_map hG (measurable_merge _ _), smul_eq_mul]

private lemma sum_card_pairs (k : ℕ) :
    ∑ i ∈ Finset.range k, ((Finset.range k).filter (fun j => i < j)).card = Nat.choose k 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : ((Finset.range (k + 1)).filter (fun j => k < j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      have := Finset.mem_range.mp hj
      omega
    have h2 : ∀ i ∈ Finset.range k, ((Finset.range (k + 1)).filter (fun j => i < j)).card =
        ((Finset.range k).filter (fun j => i < j)).card + 1 := by
      intro i hi
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (Finset.mem_range.mp hi),
        Finset.card_insert_of_notMem (by simp)]
    rw [h1, add_zero, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih]
    simp [Nat.choose_succ_succ, add_comm]

variable {birthRate ν : ℝ} {η : Measure ℝ}

theorem totalRate_pos (hb : 0 < birthRate) (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    0 < totalRate birthRate ν k := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 0 < (k : ℝ) * birthRate := mul_pos h1 hb
  have h3 : 0 ≤ (Nat.choose k 2 : ℝ) * ν := mul_nonneg (Nat.cast_nonneg _) hν
  exact add_pos_of_pos_of_nonneg h2 h3

theorem lintegral_markLaw_countStep [IsProbabilityMeasure η] {k : ℕ} (hk : 1 ≤ k)
    (hb : 0 < birthRate) (hν : 0 ≤ ν) (g : ℕ → ℝ≥0∞) :
    ∫⁻ e, g (countStep k e) ∂markLaw birthRate ν η k =
      ENNReal.ofReal ((k : ℝ) * birthRate / totalRate birthRate ν k) * g (k + 1) +
      ENNReal.ofReal ((Nat.choose k 2 : ℝ) * ν / totalRate birthRate ν k) * g (k - 1) := by
  have hr := totalRate_pos hb hν hk
  rw [lintegral_markLaw birthRate ν η k (G := fun e => g (countStep k e))
    ((Measurable.of_discrete (f := g)).comp (measurable_countStep k))]
  congr 1
  · have h : ∀ i ∈ Finset.range k, ENNReal.ofReal (birthRate / totalRate birthRate ν k) *
        g (countStep k (.inl i)) =
        ENNReal.ofReal (birthRate / totalRate birthRate ν k) * g (k + 1) := fun i hi => by
      rw [countStep_inl (Finset.mem_range.mp hi) hk]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  · have h : ∀ i ∈ Finset.range k, ∑ j ∈ (Finset.range k).filter (fun j => i < j),
        ENNReal.ofReal (ν / totalRate birthRate ν k) *
          ∫⁻ γ, g (countStep k (.inr (i, j, γ))) ∂η =
        (((Finset.range k).filter (fun j => i < j)).card : ℝ≥0∞) *
          (ENNReal.ofReal (ν / totalRate birthRate ν k) * g (k - 1)) := by
      intro i _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj, hij⟩ := Finset.mem_filter.mp hj
      simp_rw [countStep_inr hij (Finset.mem_range.mp hj)]
      rw [lintegral_const, measure_univ, mul_one]
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Nat.cast_sum, sum_card_pairs, ← mul_assoc,
      mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem isProbabilityMeasure_markLaw [IsProbabilityMeasure η] {k : ℕ} (hk : 1 ≤ k)
    (hb : 0 < birthRate) (hν : 0 ≤ ν) : IsProbabilityMeasure (markLaw birthRate ν η k) := by
  have hr := totalRate_pos hb hν hk
  constructor
  have h := lintegral_markLaw_countStep (η := η) hk hb hν fun _ => 1
  rw [lintegral_one, mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_div] at h
  rw [h, ← totalRate, div_self hr.ne', ENNReal.ofReal_one]

theorem markLaw_split {k : ℕ} (hb : 0 < birthRate) (hν : 0 ≤ ν) (hk : 1 ≤ k) :
    markLaw birthRate ν η k (Set.range Sum.inl) =
      ENNReal.ofReal ((k : ℝ) * birthRate / totalRate birthRate ν k) := by
  have hr := totalRate_pos hb hν hk
  rw [← lintegral_indicator_one measurableSet_range_inl,
    lintegral_markLaw birthRate ν η k (measurable_one.indicator measurableSet_range_inl)]
  have h1 : ∀ i j (γ : ℝ), (Set.range (Sum.inl : ℕ → Event)).indicator (1 : Event → ℝ≥0∞)
      (Sum.inr (i, j, γ)) = 0 := fun i j γ => Set.indicator_of_notMem (by simp) _
  have h2 : ∀ i, (Set.range (Sum.inl : ℕ → Event)).indicator (1 : Event → ℝ≥0∞)
      (Sum.inl i) = 1 := fun i => Set.indicator_of_mem (Set.mem_range_self i) _
  simp_rw [h1, h2]
  simp only [lintegral_zero, mul_zero, Finset.sum_const_zero, add_zero, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

theorem markLaw_merge [IsProbabilityMeasure η] {k : ℕ} (hb : 0 < birthRate) (hν : 0 ≤ ν)
    (hk : 1 ≤ k) :
    markLaw birthRate ν η k (Set.range Sum.inr) =
      ENNReal.ofReal (1 - (k : ℝ) * birthRate / totalRate birthRate ν k) := by
  have := isProbabilityMeasure_markLaw (η := η) hk hb hν
  have hr := totalRate_pos hb hν hk
  rw [← Set.compl_range_inl, prob_compl_eq_one_sub measurableSet_range_inl, markLaw_split hb hν hk,
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

theorem measurableSet_validEvent (k : ℕ) : MeasurableSet {e | ValidEvent k e} := by
  refine measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, ?_⟩
  have h1 : MeasurableSet {p : ℕ × ℕ × ℝ | p.1 < p.2.1} :=
    measurableSet_lt measurable_fst (by fun_prop)
  have h2 : MeasurableSet {p : ℕ × ℕ × ℝ | p.2.1 < k} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h3 : MeasurableSet {p : ℕ × ℕ × ℝ | p.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem ae_markLaw_validEvent [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1) (k : ℕ) :
    ∀ᵐ e ∂markLaw birthRate ν η k, ValidEvent k e := by
  have hs := (measurableSet_validEvent k).compl
  have h0 : η (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub measurableSet_Icc, hη, tsub_self]
  change markLaw birthRate ν η k {e | ValidEvent k e}ᶜ = 0
  rw [← lintegral_indicator_one hs, lintegral_markLaw birthRate ν η k (measurable_one.indicator hs)]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro i _
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hj, hij⟩ := Finset.mem_filter.mp hj
    have h1 : ∀ γ : ℝ, {e | ValidEvent k e}ᶜ.indicator (1 : Event → ℝ≥0∞) (.inr (i, j, γ)) =
        (Set.Icc (0 : ℝ) 1)ᶜ.indicator 1 γ := by
      intro γ
      by_cases hγ : γ ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_notMem (show Sum.inr (i, j, γ) ∉ {e | ValidEvent k e}ᶜ from
          fun h => h ⟨hij, Finset.mem_range.mp hj, hγ⟩),
          Set.indicator_of_notMem (show γ ∉ (Set.Icc (0 : ℝ) 1)ᶜ from fun h => h hγ)]
      · rw [Set.indicator_of_mem (show Sum.inr (i, j, γ) ∈ {e | ValidEvent k e}ᶜ from
          fun h => hγ h.2.2), Set.indicator_of_mem (show γ ∈ (Set.Icc (0 : ℝ) 1)ᶜ from hγ)]
        rfl
    simp_rw [h1]
    rw [lintegral_indicator_one measurableSet_Icc.compl, h0, mul_zero]
  · intro i hi
    rw [Set.indicator_of_notMem, mul_zero]
    exact fun h => h (Finset.mem_range.mp hi)

/-- **One jump of the birth–hybridization process.** For `0 < birthRate`, `0 ≤ ν`, a probability
measure `η` and `1 ≤ k`, the law of one jump out of `k` lineages is a probability measure, its
waiting time is exponential of rate `r = totalRate birthRate ν k`, its event is a split with
probability `k * birthRate / r` and a merge with probability `1 - k * birthRate / r`. -/
theorem jumpLaw_facts [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν) {k : ℕ}
    (hk : 1 ≤ k) :
    IsProbabilityMeasure (jumpLaw birthRate ν η k) ∧
      HasLaw Prod.fst (expMeasure (totalRate birthRate ν k)) (jumpLaw birthRate ν η k) ∧
      jumpLaw birthRate ν η k {x | ∃ i, x.2 = Sum.inl i} =
        ENNReal.ofReal ((k : ℝ) * birthRate / totalRate birthRate ν k) ∧
      jumpLaw birthRate ν η k {x | ∃ i j γ, x.2 = Sum.inr (i, j, γ)} =
        ENNReal.ofReal (1 - (k : ℝ) * birthRate / totalRate birthRate ν k) := by
  have h1 := isProbabilityMeasure_markLaw (η := η) hk hb hν
  have h2 := isProbabilityMeasure_expMeasure (totalRate_pos hb hν hk)
  rw [jumpLaw_eq]
  refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · have h : {x : Jump | ∃ i, x.2 = Sum.inl i} = Set.univ ×ˢ Set.range Sum.inl := by
      ext x
      simp [eq_comm]
    rw [h, Measure.prod_prod, measure_univ, one_mul, markLaw_split hb hν hk]
  · have h : {x : Jump | ∃ i j γ, x.2 = Sum.inr (i, j, γ)} = Set.univ ×ˢ Set.range Sum.inr := by
      ext x
      simp [eq_comm]
    rw [h, Measure.prod_prod, measure_univ, one_mul, markLaw_merge hb hν hk]

/-! ### The law of the history from `k` lineages -/

/-- The rate of the next event out of `k` lineages, `totalRate birthRate ν k` for `1 ≤ k`. The
count `0` does not occur in a history started from one lineage; its value here is that of one
lineage. -/
def eventRate (birthRate ν : ℝ) (k : ℕ) : ℝ := totalRate birthRate ν (max k 1)

/-- The law of the next event out of `k` lineages, `markLaw birthRate ν η k` for `1 ≤ k`. The count
`0` does not occur in a history started from one lineage; its value here is that of one lineage. -/
noncomputable def eventLaw (birthRate ν : ℝ) (η : Measure ℝ) (k : ℕ) : Measure Event :=
  markLaw birthRate ν η (max k 1)

/-- **Law of the birth–hybridization history.** The law of the marked jump history of the
birth–hybridization process started from `k` lineages, as a kernel in `k`: out of `k` lineages the
next event comes after an exponential time of rate `eventRate birthRate ν k` and has law
`eventLaw birthRate ν η k`, and `countStep` gives the number of lineages after it. The prior uses
the history started from one lineage. -/
noncomputable def historyLaw (birthRate ν : ℝ) (η : Measure ℝ) : Kernel ℕ History :=
  pathLaw (eventRate birthRate ν) (eventLaw birthRate ν η) countStep

theorem eventRate_pos (hb : 0 < birthRate) (hν : 0 ≤ ν) (k : ℕ) : 0 < eventRate birthRate ν k :=
  totalRate_pos hb hν (le_max_right k 1)

theorem isProbabilityMeasure_eventLaw [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν)
    (k : ℕ) : IsProbabilityMeasure (eventLaw birthRate ν η k) :=
  isProbabilityMeasure_markLaw (le_max_right k 1) hb hν

theorem stepLaw_eq_jumpLaw {k : ℕ} (hk : 1 ≤ k) :
    stepLaw (eventRate birthRate ν) (eventLaw birthRate ν η) k = jumpLaw birthRate ν η k := by
  rw [stepLaw, eventRate, eventLaw, max_eq_left hk, jumpLaw_eq]

/-- **Histories are valid.** For a probability measure `η` with `η [0, 1] = 1`, `0 < birthRate`,
`0 ≤ ν` and `1 ≤ k`, almost surely every waiting time of the history started from `k` lineages is
positive and every event is valid among the lineages present before it. -/
theorem ae_historyLaw_valid [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1)
    (hb : 0 < birthRate) (hν : 0 ≤ ν) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂historyLaw birthRate ν η k,
      ∀ n, 0 < (ω n).1 ∧ ValidEvent (chain countStep k ω n) (ω n).2 := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  have h := ae_pathLaw_forall (m := eventLaw birthRate ν η) (eventRate_pos hb hν)
    measurable_countStep (p := fun k j => 1 ≤ k → ValidEvent k j.2) (fun k => ?_) (fun k => ?_) k
  · filter_upwards [h, ae_pathLaw_pos (m := eventLaw birthRate ν η) (eventRate_pos hb hν)
      measurable_countStep k] with ω h1 h2 n
    exact ⟨h2 n, h1 n (one_le_chain hk ω n)⟩
  · by_cases hk : 1 ≤ k
    · simp only [hk, true_imp_iff]
      exact (measurableSet_validEvent k).preimage measurable_snd
    · simp only [hk, false_imp_iff]
      exact MeasurableSet.univ
  · by_cases hk : 1 ≤ k
    · have h1 := ae_markLaw_validEvent (birthRate := birthRate) (ν := ν) hη k
      have := isProbabilityMeasure_expMeasure (eventRate_pos hb hν k)
      have h2 : ∀ᵐ e ∂eventLaw birthRate ν η k, 1 ≤ k → ValidEvent k e := by
        rw [eventLaw, max_eq_left hk]
        exact h1.mono fun e he _ => he
      exact (measurePreserving_snd (μ := expMeasure (eventRate birthRate ν k))
        (ν := eventLaw birthRate ν η k)).quasiMeasurePreserving.ae h2
    · exact ae_of_all _ fun j h => absurd h hk

/-- **No accumulation of events.** For a probability measure `η`, `0 < birthRate` and `0 ≤ ν`, for
every starting number of lineages, almost surely the event times of the birth–hybridization history
tend to infinity. -/
theorem ae_historyLaw_tendsto [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν) (k : ℕ) :
    ∀ᵐ ω ∂historyLaw birthRate ν η k, Tendsto (jumpTime ω) atTop atTop := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  refine ae_tendsto_jumpTime (eventRate_pos hb hν) measurable_countStep
    (V := fun k => ((max k 1 : ℕ) : ℝ≥0∞)) (θ := 2 * birthRate) (by positivity)
    (fun k => ENNReal.natCast_ne_top _) (fun k => ?_) k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- one lineage always splits
    have hr : totalRate birthRate ν 1 = birthRate := by simp [totalRate]
    have h1 : ∫⁻ e, ((max (countStep 0 e) 1 : ℕ) : ℝ≥0∞) ∂eventLaw birthRate ν η 0 = 2 := by
      rw [eventLaw, zero_max, lintegral_markLaw birthRate ν η 1
        (G := fun e => ((max (countStep 0 e) 1 : ℕ) : ℝ≥0∞))
        ((Measurable.of_discrete (f := fun k : ℕ => ((max k 1 : ℕ) : ℝ≥0∞))).comp
          (measurable_countStep 0)), hr, div_self hb.ne']
      simp [countStep]
    rw [h1, eventRate, zero_max, hr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add zero_le_one zero_le_two, ← ENNReal.ofReal_mul hb.le]
    simp only [Nat.cast_one, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · have hk1 : 1 ≤ k := hk
    have hr := totalRate_pos hb hν hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hk' : (0 : ℝ) ≤ k - 1 := sub_nonneg.mpr (by exact_mod_cast hk1)
    set c : ℝ := (Nat.choose k 2 : ℝ) * ν with hc
    have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hν
    have hrc : totalRate birthRate ν k = k * birthRate + c := rfl
    have h1 : ENNReal.ofReal (c / totalRate birthRate ν k) * ((max (k - 1) 1 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (c / totalRate birthRate ν k * (k - 1)) := by
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · obtain rfl : k = 1 := by omega
        simp [hc]
      · rw [max_eq_left (by omega), ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast, Nat.cast_sub hk1, Nat.cast_one]
    have h2 : ∫⁻ e, ((max (countStep k e) 1 : ℕ) : ℝ≥0∞) ∂eventLaw birthRate ν η k =
        ENNReal.ofReal (k * birthRate / totalRate birthRate ν k * (k + 1) +
          c / totalRate birthRate ν k * (k - 1)) := by
      have h3 : ENNReal.ofReal (k * birthRate / totalRate birthRate ν k) * ((k + 1 : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal (k * birthRate / totalRate birthRate ν k * (k + 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, Nat.cast_add,
          Nat.cast_one]
      rw [eventLaw, max_eq_left hk1, lintegral_markLaw_countStep hk1 hb hν
        fun k => ((max k 1 : ℕ) : ℝ≥0∞), ← hc, h1, max_eq_left (by omega : 1 ≤ k + 1), h3,
        ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [h2, eventRate, max_eq_left hk1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    rw [hrc]
    ring

/-! ### Transition equations of the history -/

/-- The histories that agree with `h` on the first `n` jumps, extended by a fixed jump. -/
private def extendPrefix (n : ℕ) (h : Fin n → Jump) : History :=
  fun i => if hi : i < n then h ⟨i, hi⟩ else (0, .inl 0)

private lemma measurable_extendPrefix (n : ℕ) : Measurable (extendPrefix n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i < n
  · simp only [extendPrefix, hi, dite_true]
    fun_prop
  · simp only [extendPrefix, hi, dite_false]
    fun_prop

private lemma length_jumpPrefixState (n : ℕ) (h : Fin n → Jump) :
    (jumpPrefixState n h).active.length = chain countStep 1 (extendPrefix n h) n :=
  length_grow _ n

private lemma chain_congr {n : ℕ} {ω ω' : History} (h : ∀ i < n, ω i = ω' i) (k : ℕ) :
    chain countStep k ω n = chain countStep k ω' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih fun i hi => h i (by omega), chain, h n (by omega)]

private lemma length_jumpPrefixState_jumpPrefix (n : ℕ) (ω : History) :
    (jumpPrefixState n (jumpPrefix n ω)).active.length = chain countStep 1 ω n := by
  rw [length_jumpPrefixState]
  exact chain_congr (fun i hi => by simp [extendPrefix, jumpPrefix, hi]) 1

private lemma measurable_jumpPrefix (n : ℕ) : Measurable (jumpPrefix n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

/-- The conditional law of the next jump, joined to the first `n` jumps, depends measurably on
these jumps. -/
private lemma measurable_nextJump [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν)
    (n : ℕ) : Measurable fun h : Fin n → Jump => Measure.map (fun x => (h, x))
      (jumpLaw birthRate ν η (jumpPrefixState n h).active.length) := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  obtain ⟨J, hJ⟩ : ∃ J, J = stepLaw (eventRate birthRate ν) (eventLaw birthRate ν η) := ⟨_, rfl⟩
  have hJp : ∀ k, IsProbabilityMeasure (J k) := hJ ▸ isProbabilityMeasure_stepLaw
    (eventRate_pos (ν := ν) hb hν) (eventLaw birthRate ν η)
  have hc : Measurable fun h : Fin n → Jump => chain countStep 1 (extendPrefix n h) n :=
    (measurable_chain measurable_countStep 1 n).comp (measurable_extendPrefix n)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h1 : ∀ h : Fin n → Jump, Measure.map (fun x => (h, x))
      (jumpLaw birthRate ν η (jumpPrefixState n h).active.length) s =
      J (chain countStep 1 (extendPrefix n h) n) (Prod.mk h ⁻¹' s) := by
    intro h
    rw [Measure.map_apply measurable_prodMk_left hs, length_jumpPrefixState, hJ,
      stepLaw_eq_jumpLaw (one_le_chain le_rfl _ n)]
  simp_rw [h1]
  have h2 : Measurable fun p : (Fin n → Jump) × ℕ => J p.2 (Prod.mk p.1 ⁻¹' s) :=
    measurable_from_prod_countable_left fun k => measurable_measure_prodMk_left (ν := J k) hs
  exact h2.comp (measurable_id.prodMk hc)

/-- **Existence of the history law.** For a probability measure `η`, `0 < birthRate` and `0 ≤ ν`,
the law of the history started from one lineage satisfies the competing-clock transition equations:
given the first `n` jumps, the next one has law `jumpLaw birthRate ν η k`, where `k` is the number
of lineages after these jumps. -/
theorem hasJumpLaws_historyLaw [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν) :
    HasJumpLaws (historyLaw birthRate ν η 1) birthRate ν η := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  intro n
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun ω : History => (jumpPrefix n ω, ω n) :=
    (measurable_jumpPrefix n).prodMk (measurable_pi_apply n)
  have hK := measurable_nextJump (η := η) hb hν n
  have hL : Measurable fun h : Fin n → Jump => ∫⁻ x, f x ∂Measure.map (fun x => (h, x))
      (jumpLaw birthRate ν η (jumpPrefixState n h).active.length) :=
    (Measure.measurable_lintegral hf).comp hK
  rw [lintegral_map hf hm, Measure.lintegral_bind hK.aemeasurable hf.aemeasurable,
    lintegral_map hL (measurable_jumpPrefix n),
    historyLaw, lintegral_pathLaw_splice (eventRate_pos hb hν) measurable_countStep 1 n
      (F := fun ω => f (jumpPrefix n ω, ω n)) (hf.comp hm)]
  refine lintegral_congr fun ω => ?_
  have h1 : ∀ ω', jumpPrefix n (splice n ω ω') = jumpPrefix n ω := fun ω' => by
    funext i
    simp [jumpPrefix, splice]
  have h2 : ∀ ω', splice n ω ω' n = ω' 0 := fun ω' => by simp [splice]
  simp_rw [h1, h2]
  rw [lintegral_pathLaw_eval_zero (eventRate_pos hb hν) measurable_countStep _
    (F := fun j => f (jumpPrefix n ω, j)) (hf.comp measurable_prodMk_left),
    stepLaw_eq_jumpLaw (one_le_chain le_rfl _ n),
    lintegral_map hf measurable_prodMk_left, length_jumpPrefixState_jumpPrefix]

/-- **Uniqueness of the history law.** Two probability measures on histories that satisfy the
competing-clock transition equations with the same rates `birthRate`, `ν` and the same inheritance
law `η` are equal. No sign condition on the rates is needed. -/
theorem HasJumpLaws.unique {P Q : Measure History} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : HasJumpLaws P birthRate ν η) (hQ : HasJumpLaws Q birthRate ν η) :
    Q = P := by
  have hprefix : ∀ n, Q.map (jumpPrefix n) = P.map (jumpPrefix n) := by
    intro n
    induction n with
    | zero =>
      have h : jumpPrefix 0 = fun _ : History => (Fin.elim0 : Fin 0 → Jump) :=
        funext fun ω => Subsingleton.elim _ _
      rw [h, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    | succ n ih =>
      set g : (Fin n → Jump) × Jump → (Fin (n + 1) → Jump) :=
        fun p i => if hi : (i : ℕ) < n then p.1 ⟨i, hi⟩ else p.2 with hg
      have hgm : Measurable g := by
        refine measurable_pi_iff.mpr fun i => ?_
        by_cases hi : (i : ℕ) < n
        · simp only [hg, hi, dite_true]
          fun_prop
        · simp only [hg, hi, dite_false]
          fun_prop
      have hm : Measurable fun ω : History => (jumpPrefix n ω, ω n) :=
        (measurable_jumpPrefix n).prodMk (measurable_pi_apply n)
      have h1 : jumpPrefix (n + 1) = g ∘ fun ω => (jumpPrefix n ω, ω n) := by
        funext ω i
        by_cases hi : (i : ℕ) < n
        · simp [hg, hi, jumpPrefix]
        · have : (i : ℕ) = n := by omega
          simp [hg, jumpPrefix, this]
      rw [h1, ← Measure.map_map hgm hm, ← Measure.map_map hgm hm, hP n, hQ n, ih]
  refine IsProjectiveLimit.unique (P := fun I => P.map I.restrict) (fun I => ?_) fun I => rfl
  set n := I.sup id + 1 with hn
  have hI : ∀ i ∈ I, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h1 : (I.restrict : History → _) =
      (fun h : Fin n → Jump => fun i : I => h ⟨i, hI i i.2⟩) ∘ jumpPrefix n := rfl
  have h2 : Measurable fun h : Fin n → Jump => fun i : I => h ⟨i, hI i i.2⟩ := by fun_prop
  change Q.map I.restrict = P.map I.restrict
  rw [h1, ← Measure.map_map h2 (measurable_jumpPrefix n),
    ← Measure.map_map h2 (measurable_jumpPrefix n), hprefix]

/-! ### The lineage count -/

theorem measurable_lineageCount (t : ℝ) : Measurable fun ω : History => lineageCount ω t := by
  simp_rw [lineageCount_eq_path]
  exact measurable_path measurable_countStep 1 t

theorem one_le_lineageCount (ω : History) (t : ℝ) : 1 ≤ lineageCount ω t := by
  rw [lineageCount_eq_path]
  exact one_le_chain le_rfl _ _

/-- The law of the lineage count after the next event. -/
private lemma markLaw_real_countStep [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (markLaw birthRate ν η k).real {e | countStep k e = j} =
      (if j = k + 1 then (k : ℝ) * birthRate / totalRate birthRate ν k else 0) +
        if j + 1 = k then (Nat.choose k 2 : ℝ) * ν / totalRate birthRate ν k else 0 := by
  have hr := totalRate_pos hb hν hk
  have hs : MeasurableSet {e | countStep k e = j} :=
    measurable_countStep k (measurableSet_singleton j)
  have h1 : (0 : ℝ) ≤ (k : ℝ) * birthRate / totalRate birthRate ν k := by positivity
  have h2 : (0 : ℝ) ≤ (Nat.choose k 2 : ℝ) * ν / totalRate birthRate ν k := by positivity
  have h := lintegral_markLaw_countStep (η := η) hk hb hν (({j} : Set ℕ).indicator 1)
  have h3 : ∫⁻ e, ({j} : Set ℕ).indicator 1 (countStep k e) ∂markLaw birthRate ν η k =
      markLaw birthRate ν η k {e | countStep k e = j} := lintegral_indicator_one hs
  rw [measureReal_def, ← h3, h]
  by_cases hj1 : j = k + 1
  · have hj2 : ¬ j + 1 = k := by omega
    have hj3 : k - 1 ∉ ({j} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
    rw [Set.indicator_of_mem (by simp [hj1]), Set.indicator_of_notMem hj3, ite_eq_left hj1,
      ite_eq_right hj2]
    simp [ENNReal.toReal_ofReal h1]
  · have hj3 : k + 1 ∉ ({j} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
    rw [Set.indicator_of_notMem hj3, ite_eq_right hj1]
    by_cases hj2 : j + 1 = k
    · have hj4 : k - 1 ∈ ({j} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
      rw [Set.indicator_of_mem hj4, ite_eq_left hj2]
      simp [ENNReal.toReal_ofReal h2]
    · have hj4 : k - 1 ∉ ({j} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
      rw [Set.indicator_of_notMem hj4, ite_eq_right hj2]
      simp

/-- **The lineage count is a continuous-time Markov chain.** For a probability measure `η`,
`0 < birthRate` and `0 ≤ ν`, the lineage count of the history started from one lineage satisfies
`HasCountDynamics`: it is almost surely at least `1` at all times, it satisfies the Markov equations
at finitely many times with a semigroup of Markov kernels, and the derivative of these kernels at
time `0` out of a positive count is `countGenerator birthRate ν`, with rate `k * birthRate` from `k`
to `k + 1` and rate `choose k 2 * ν` from `k` to `k - 1`. -/
theorem hasCountDynamics_historyLaw [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν) :
    HasCountDynamics (historyLaw birthRate ν η 1) birthRate ν := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  have hr := eventRate_pos hb hν
  have hT := ae_historyLaw_tendsto (η := η) hb hν
  refine ⟨fun t => (measurable_lineageCount t).aemeasurable,
    ae_of_all _ fun ω t => one_le_lineageCount ω t,
    fun t => transition (eventRate birthRate ν) (eventLaw birthRate ν η) countStep (t : ℝ),
    fun t => isMarkovKernel_transition hr measurable_countStep t, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    dsimp only
    rw [NNReal.coe_zero]
    exact transition_zero hr measurable_countStep k
  · intro t k hk
    rw [transition_apply measurable_countStep]
    refine (congrArg _ (Set.eq_empty_of_forall_notMem fun ω hω => ?_)).trans measure_empty
    have h1 := one_le_chain hk ω (jumpCount ω t)
    have h2 : path countStep k ω t = 0 := hω
    rw [path] at h2
    omega
  · intro s t k _
    dsimp only
    rw [NNReal.coe_add]
    exact transition_add hr measurable_countStep hT s.2 t.2 k
  · intro s t n u a k B hu
    simp_rw [lineageCount_eq_path]
    rw [transition_apply measurable_countStep]
    exact pathLaw_restart hr measurable_countStep hT 1 k s.2 t.2 (fun i => (u i : ℝ))
      (fun i => NNReal.coe_le_coe.mpr (hu i)) a B
  · intro k j hk
    have h := tendsto_transition_sub_div (m := eventLaw birthRate ν η) hr measurable_countStep k j
    have hv : eventRate birthRate ν k * ((eventLaw birthRate ν η k).real {e | countStep k e = j} -
        if j = k then 1 else 0) = countGenerator birthRate ν k j := by
      have hr' := totalRate_pos hb hν hk
      rw [eventRate, eventLaw, max_eq_left hk, markLaw_real_countStep hb hν hk, countGenerator]
      split_ifs <;> first | omega | (field_simp; ring)
    rw [hv] at h
    have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact NNReal.coe_pos.mpr ht
    exact h.comp hcoe

end WantedExt.Biology.BirthHybridizationPriorWanted
