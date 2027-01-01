/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.NetworkMeasurability
public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.Yule
import Mathlib.Data.Nat.Choose.Cast

/-!
# Birth–hybridization prior on species networks

This file proves `exists_birth_hybridization_prior`: the competing-clock transitions of the
birth–hybridization process determine a unique law on marked jump histories, and the network read
at the present from such a history is almost surely a rooted time-calibrated binary species network,
whose law is the prior.

## Main results

* `ae_isSpeciesNetwork`: almost surely the network at the present is a species network with one tip
  per lineage.
* `historyLaw_hasParallelBranches_pos`: with a positive hybridization rate the network has parallel
  branches with positive probability.
* `exists_birth_hybridization_prior`: the prior and its properties.
-/

@[expose] public section

namespace WantedExt.Biology.BirthHybridizationPriorWanted

open MeasureTheory ProbabilityTheory Filter Topology
open ProbabilityTheory.MarkedJump
open scoped ENNReal NNReal

variable {birthRate ν t₀ : ℝ} {η : Measure ℝ}

/-- **Regular histories.** For a probability measure `η` with `η [0, 1] = 1`, `0 < birthRate` and
`0 ≤ ν`, almost every birth–hybridization history started from one lineage has positive waiting
times, valid events and event times that tend to infinity. -/
theorem ae_regularHistory [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1)
    (hb : 0 < birthRate) (hν : 0 ≤ ν) :
    ∀ᵐ ω ∂historyLaw birthRate ν η 1, RegularHistory ω := by
  filter_upwards [ae_historyLaw_valid hη hb hν le_rfl, ae_historyLaw_tendsto hb hν 1] with ω h1 h2
  exact ⟨fun n => by rw [length_grow]; exact h1 n, h2⟩

/-- **No event at the present.** For a probability measure `η`, `0 < birthRate`, `0 ≤ ν` and
`0 < t₀`, almost surely no event of the birth–hybridization history started from one lineage comes
exactly at time `t₀`. -/
theorem ae_arrival_ne [IsProbabilityMeasure η] (hb : 0 < birthRate) (hν : 0 ≤ ν) (ht₀ : 0 < t₀) :
    ∀ᵐ ω ∂historyLaw birthRate ν η 1, ∀ n, arrival ω n ≠ t₀ := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν
  refine ae_all_iff.mpr fun n => ?_
  cases n with
  | zero => exact ae_of_all _ fun ω => by simpa [arrival] using ht₀.ne
  | succ n =>
    have h := pathLaw_jumpTime_eq (m := eventLaw birthRate ν η) (eventRate_pos hb hν)
      measurable_countStep 1 n t₀
    exact measure_eq_zero_iff_ae_notMem.mp h

theorem RegularHistory.arrival_eventCount {ω : History} (h : RegularHistory ω) (ht₀ : 0 < t₀) :
    arrival ω (eventCount ω t₀) ≤ t₀ ∧ t₀ < arrival ω (eventCount ω t₀ + 1) :=
  (jumpCount_eq_iff_of_pos (fun n => (h.1 n).1) h.2 ht₀.le _).mp rfl

/-- **The network at the present.** For a probability measure `η` with `η [0, 1] = 1`,
`0 < birthRate`, `0 ≤ ν` and `0 < t₀`, for almost every birth–hybridization history started from one
lineage, the network read at elapsed time `t₀` is a rooted binary species network with origin age
`t₀`, and it has one tip for each lineage at time `t₀`. -/
theorem ae_isSpeciesNetwork [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1)
    (hb : 0 < birthRate) (hν : 0 ≤ ν) (ht₀ : 0 < t₀) :
    ∀ᵐ ω ∂historyLaw birthRate ν η 1, IsSpeciesNetwork t₀ (networkAt t₀ ω) ∧
      (tips (networkAt t₀ ω)).card = lineageCount ω t₀ := by
  filter_upwards [ae_regularHistory hη hb hν, ae_arrival_ne hb hν ht₀] with ω h1 h2
  have h3 := (wellFormed_grow h1.1 (eventCount ω t₀)).isSpeciesNetwork_closeAt
    (lt_of_le_of_ne (h1.arrival_eventCount ht₀).1 (h2 _))
  refine ⟨h3.1, ?_⟩
  rw [networkAt_eq_closeAt, h3.2, Nat.card_Ico, Nat.add_sub_cancel_left]
  rfl

/-- For a positive hybridization rate, the second event is a merge and both of the first two waiting
times are at most `c`, with positive probability. -/
private lemma historyLaw_second_merge_pos [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1)
    (hb : 0 < birthRate) (hν : 0 < ν) {c : ℝ} (hc : 0 < c) :
    0 < historyLaw birthRate ν η 1 {ω | ω 0 ∈ Set.Iic c ×ˢ (Set.univ : Set Event) ∧
      ω 1 ∈ Set.Iic c ×ˢ Set.range (Sum.inr : ℕ × ℕ × ℝ → Event)} := by
  have := isProbabilityMeasure_eventLaw (η := η) hb hν.le
  have hr := eventRate_pos hb hν.le
  have hA : MeasurableSet (Set.Iic c ×ˢ (Set.univ : Set Event)) := measurableSet_Iic.prod .univ
  have hB : MeasurableSet (Set.Iic c ×ˢ Set.range (Sum.inr : ℕ × ℕ × ℝ → Event)) :=
    measurableSet_Iic.prod measurableSet_range_inr
  have hexp : ∀ k, expMeasure (eventRate birthRate ν k) (Set.Iic c) ≠ 0 := by
    intro k
    have := isProbabilityMeasure_expMeasure (hr k)
    rw [← ofReal_cdf, cdf_expMeasure_eq (hr k), ite_eq_left hc.le]
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (hr k) hc
  have h1 : ∀ᵐ j ∂stepLaw (eventRate birthRate ν) (eventLaw birthRate ν η) 1,
      countStep 1 j.2 = 2 := by
    have h2 : ∀ᵐ e ∂eventLaw birthRate ν η 1, countStep 1 e = 2 := by
      filter_upwards [ae_markLaw_validEvent (birthRate := birthRate) (ν := ν) hη 1] with e he
      rcases e with i | ⟨i, j, γ⟩
      · exact countStep_inl he le_rfl
      · have h3 : i < j ∧ j < 1 := ⟨he.1, he.2.1⟩
        omega
    have := isProbabilityMeasure_expMeasure (hr 1)
    exact (measurePreserving_snd (μ := expMeasure (eventRate birthRate ν 1))
      (ν := eventLaw birthRate ν η 1)).quasiMeasurePreserving.ae h2
  rw [historyLaw, pathLaw_eval_zero_one hr measurable_countStep 1 hA hB, pos_iff_ne_zero,
    setLIntegral_congr_fun_ae hA (h1.mono fun j hj _ => by rw [hj]), setLIntegral_const]
  refine mul_ne_zero ?_ ?_
  · rw [stepLaw, Measure.prod_prod, eventLaw, max_eq_left one_le_two, markLaw_merge hb hν.le
      one_le_two]
    refine mul_ne_zero (hexp 2) (ENNReal.ofReal_pos.mpr ?_).ne'
    have hr2 := totalRate_pos hb hν.le one_le_two
    rw [sub_pos, div_lt_one hr2]
    simp [totalRate, hν]
  · rw [stepLaw, Measure.prod_prod, measure_univ, mul_one]
    exact hexp 1

/-- **Parallel branches.** For a probability measure `η` with `η [0, 1] = 1`, `0 < birthRate`,
`0 < ν` and `0 < t₀`, with positive probability the network read at elapsed time `t₀` from a
birth–hybridization history started from one lineage has two distinct edges with the same
endpoints. -/
theorem historyLaw_hasParallelBranches_pos [IsProbabilityMeasure η]
    (hη : η (Set.Icc (0 : ℝ) 1) = 1) (hb : 0 < birthRate) (hν : 0 < ν) (ht₀ : 0 < t₀) :
    0 < historyLaw birthRate ν η 1 {ω | HasParallelBranches (networkAt t₀ ω)} := by
  refine (historyLaw_second_merge_pos hη hb hν (half_pos ht₀)).trans_le (measure_mono_ae ?_)
  filter_upwards [ae_regularHistory hη hb hν.le] with ω h1 h2
  have h3 : arrival ω 2 ≤ t₀ := by
    have h4 : (ω 0).1 ≤ t₀ / 2 := h2.1.1
    have h5 : (ω 1).1 ≤ t₀ / 2 := h2.2.1
    simp only [arrival, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith
  refine hasParallelBranches_closeAt (fun n _ => (h1.1 n).2) h2.2.2 t₀ ?_
  by_contra hlt
  have h4 := (h1.arrival_eventCount ht₀).2
  have h5 := jumpTime_le_jumpTime (fun n => (h1.1 n).1)
    (show eventCount ω t₀ + 1 ≤ 2 by omega)
  exact absurd (h4.trans_le h5) (not_lt.mpr h3)

/-- Conditioning the law of the network on the number of tips is conditioning the history on the
lineage count at the present. -/
private lemma cond_card_tips_eq {P : Measure History}
    (h : ∀ᵐ ω ∂P, (tips (networkAt t₀ ω)).card = lineageCount ω t₀) (n : ℕ) :
    (P.map (networkAt t₀))[|{G | (tips G).card = n}] =
      (P[|{ω | lineageCount ω t₀ = n}]).map (networkAt t₀) := by
  have hS : MeasurableSet {G : Network | (tips G).card = n} :=
    measurable_card_tips (measurableSet_singleton n)
  have hae : networkAt t₀ ⁻¹' {G | (tips G).card = n} =ᵐ[P] {ω | lineageCount ω t₀ = n} := by
    refine Filter.eventuallyEqSet_iff.mpr (h.mono fun ω hω => ?_)
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hω]
  have hN := measurable_networkAt t₀
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul, Measure.map_apply hN hS,
    Measure.restrict_map hN hS, measure_congr hae, Measure.restrict_congr_set hae]
  exact hN.aemeasurable

/-- For a positive hybridization rate, the total merge rate dominates the total split rate as the
number of lineages grows. -/
private lemma tendsto_mergeRate_div_splitRate (hb : 0 < birthRate) (hν : 0 < ν) :
    Tendsto (fun k : ℕ => ((Nat.choose k 2 : ℝ) * ν) / ((k : ℝ) * birthRate)) atTop atTop := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) * (ν / (2 * birthRate))) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_choose_two]
  field_simp

/-- **Birth–hybridization species-network prior.** For positive speciation rate and origin
age and nonnegative hybridization rate, there is a unique probability law on marked jump
histories with the competing-clock transitions. Its histories have no finite accumulation
of jumps and, stopped at the present, give finite rooted time-calibrated binary networks.
Active-list positions distinguish lineages even when they have the same source vertex;
edge-list positions preserve the resulting parallel branches.

The network prior is the push-forward joint law of topology, node ages and inheritance
weights. Conditioning on tip count is asserted only for a non-null conditioning event.
The lineage count is a positive-state continuous-time Markov chain with the displayed
generator. At zero hybridization rate every event is a split, the networks are species
trees and the count has the Yule law. Quadratic dominance and positive probability of
parallel branches are asserted only for positive hybridization rate.

The supplied inheritance law is any probability measure concentrated on `[0,1]`;
the uniform `(0,1)` model is the instance `η = volume.restrict (Set.Ioo 0 1)`.
The origin is retained as a unary stem vertex. The suggested informative parameter
prior on `ν/birthRate` and `birthRate - ν` is a modeling choice, not a gene-tree resolution theorem.

Source: C. Zhang, H. A. Ogilvie, A. J. Drummond and T. Stadler,
"Bayesian inference of species networks from multilocus sequence data",
Molecular Biology and Evolution 35 (2018), species-network prior and
"Simulation and MCMC Sampling without Sequence Data",
https://doi.org/10.1093/molbev/msx307. -/
theorem exists_birth_hybridization_prior
    (birthRate ν t₀ : ℝ) (hbirthRate : 0 < birthRate) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (η : Measure ℝ) [IsProbabilityMeasure η] (hη : η (Set.Icc (0 : ℝ) 1) = 1) :
    (∀ k : ℕ, 1 ≤ k →
      IsProbabilityMeasure (jumpLaw birthRate ν η k) ∧
      HasLaw Prod.fst (expMeasure (totalRate birthRate ν k)) (jumpLaw birthRate ν η k) ∧
      jumpLaw birthRate ν η k {x | ∃ i, x.2 = Sum.inl i} =
        ENNReal.ofReal ((k : ℝ) * birthRate / totalRate birthRate ν k) ∧
      jumpLaw birthRate ν η k {x | ∃ i j γ, x.2 = Sum.inr (i, j, γ)} =
        ENNReal.ofReal (1 - (k : ℝ) * birthRate / totalRate birthRate ν k)) ∧
    ∃ P : ProbabilityMeasure History,
      HasJumpLaws (P : Measure History) birthRate ν η ∧
      (∀ Q : ProbabilityMeasure History,
        HasJumpLaws (Q : Measure History) birthRate ν η → Q = P) ∧
      (∀ᵐ ω ∂(P : Measure History), RegularHistory ω) ∧
      HasCountDynamics (P : Measure History) birthRate ν ∧
      AEMeasurable (networkAt t₀) (P : Measure History) ∧
      (∀ᵐ ω ∂(P : Measure History),
        IsSpeciesNetwork t₀ (networkAt t₀ ω) ∧
        (tips (networkAt t₀ ω)).card = lineageCount ω t₀) ∧
      ∃ f : ProbabilityMeasure Network,
        (f : Measure Network) = Measure.map (networkAt t₀) (P : Measure History) ∧
        (∀ n : ℕ, (f : Measure Network) {G | (tips G).card = n} ≠ 0 →
          IsProbabilityMeasure ((f : Measure Network)[|{G | (tips G).card = n}]) ∧
          (f : Measure Network)[|{G | (tips G).card = n}] =
            Measure.map (networkAt t₀)
              ((P : Measure History)[|{ω | lineageCount ω t₀ = n}])) ∧
        (ν = 0 →
          (∀ᵐ ω ∂(P : Measure History),
            (∀ n, ∃ i, (ω n).2 = Sum.inl i) ∧ IsSpeciesTree (networkAt t₀ ω)) ∧
          (∀ t : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
            (P : Measure History).real {ω | lineageCount ω t = k} =
              Real.exp (-birthRate * t) * (1 - Real.exp (-birthRate * t)) ^ (k - 1))) ∧
        (0 < ν →
          Tendsto (fun k : ℕ => ((Nat.choose k 2 : ℝ) * ν) / ((k : ℝ) * birthRate))
            atTop atTop ∧
          0 < (f : Measure Network) {G | HasParallelBranches G}) := by
  have hP : IsProbabilityMeasure (historyLaw birthRate ν η 1) := by
    have := isProbabilityMeasure_eventLaw (η := η) hbirthRate hν
    have := isMarkovKernel_pathLaw (m := eventLaw birthRate ν η) (eventRate_pos hbirthRate hν)
      measurable_countStep
    rw [historyLaw]
    infer_instance
  have hN := measurable_networkAt t₀
  have hf : IsProbabilityMeasure ((historyLaw birthRate ν η 1).map (networkAt t₀)) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 hP
  have hnet := ae_isSpeciesNetwork hη hbirthRate hν ht₀
  refine ⟨fun k hk => jumpLaw_facts hbirthRate hν hk, ⟨historyLaw birthRate ν η 1, hP⟩,
    hasJumpLaws_historyLaw hbirthRate hν,
    fun Q hQ => have := Q.2; Subtype.ext ((hasJumpLaws_historyLaw hbirthRate hν).unique hQ),
    ae_regularHistory hη hbirthRate hν, hasCountDynamics_historyLaw hbirthRate hν,
    hN.aemeasurable, hnet, ⟨(historyLaw birthRate ν η 1).map (networkAt t₀), hf⟩, rfl,
    ?_, ?_, ?_⟩
  · exact fun n hn => ⟨cond_isProbabilityMeasure_of_finite hn
      (measure_ne_top ((historyLaw birthRate ν η 1).map (networkAt t₀)) _),
      cond_card_tips_eq (hnet.mono fun ω hω => hω.2) n⟩
  · rintro rfl
    refine ⟨?_, fun t k hk => historyLaw_real_lineageCount hbirthRate t.2 hk⟩
    filter_upwards [ae_regularHistory hη hbirthRate hν, ae_historyLaw_split hbirthRate le_rfl]
      with ω h1 h2
    have h3 : ∀ n, ∃ i, (ω n).2 = Sum.inl i := fun n => (h2 n).imp fun i hi => hi.2
    exact ⟨h3, isSpeciesTree_closeAt h1.1 h3 t₀ _⟩
  · intro hν0
    have h := (historyLaw_hasParallelBranches_pos hη hbirthRate hν0 ht₀).trans_le
      (Measure.le_map_apply hN.aemeasurable {G | HasParallelBranches G})
    exact ⟨tendsto_mergeRate_div_splitRate hbirthRate hν0, h⟩

end WantedExt.Biology.BirthHybridizationPriorWanted
