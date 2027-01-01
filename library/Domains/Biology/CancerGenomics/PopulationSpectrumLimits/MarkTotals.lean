/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Marks

/-!
# Marks selected by a carrier-count event

At positive rates, cap the root mark count by the cardinality of all pre-death
arrivals. This makes it zero if that set is infinite. Almost surely the cap
changes nothing, simultaneously at all ages and all labels.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a ν : ℝ} {u : PMF ℕ} {ω : Noise}

private theorem measurable_count (a ν : ℝ) :
    Measurable (fun p : ℝ × Noise ↦ mutationCount a ν p.2 p.1 []) := by
  refine measurable_ncard.comp (measurable_set_iff.mpr fun n ↦ measurableSet_setOfPred.mp ?_)
  have hm := (measurable_arrival ν n).comp
    (show Measurable (fun p : ℝ × Noise ↦ (p.2 []).2.2) by fun_prop)
  simp only [birthTime, zero_add, Set.mem_ofPred_eq]
  exact (measurableSet_lt hm (show Measurable (fun p : ℝ × Noise ↦ lifetime a p.2 [])
    by unfold lifetime; fun_prop)).inter (measurableSet_le hm measurable_fst)

private theorem count_le (hf : (prior a ν ω).Finite) (t : ℝ) :
    mutationCount a ν ω t [] ≤ (prior a ν ω).ncard :=
  Set.ncard_le_ncard (fun _ h ↦ h.1) hf

private theorem count_before (hν : 0 < ν) (a : ℝ) (ω : Noise) (s : ℝ) (hs : s < 0) :
    mutationCount a ν ω s [] = 0 := by
  unfold mutationCount
  refine Eq.trans (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)) (Set.ncard_empty _)
  intro n hn
  have hm : 0 ≤ mutationAge ν ω [] n := arrival_nonneg hν n _
  exact hs.not_ge ((add_nonneg (show 0 ≤ birthTime a ω [] by simp [birthTime]) hm).trans hn.2)

private theorem count_right (hf : (prior a ν ω).Finite) (s : ℝ) :
    ∀ᶠ t in 𝓝[≥] s, mutationCount a ν ω t [] = mutationCount a ν ω s [] := by
  have h : ∀ᶠ t in 𝓝[≥] s, ∀ n ∈ prior a ν ω,
      mutationAge ν ω [] n ≤ t ↔ mutationAge ν ω [] n ≤ s :=
    hf.eventually_all.mpr fun _ _ ↦ threshold_right _ _
  filter_upwards [h] with t ht
  simp only [mutationCount, birthTime, zero_add]
  congr 1
  ext n
  exact and_congr_right fun hn ↦ ht n hn

open Classical in
/-- For positive lifetime and mutation rates, the capped root count of mutations
at age `s` when the subtree population belongs to `H`, and zero otherwise. -/
public def marked (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (H : Set ℕ) : Characteristic u where
  value s w := if popSize a w s ∈ H then
    ((min (mutationCount a ν w s []) (prior a ν w).ncard : ℕ) : ℝ) else 0
  bound w := (prior a ν w).ncard
  measurable := by
    have hm : Measurable (fun p : ℝ × Noise ↦ (prior a ν p.2).ncard) :=
      (measurable_ncard.comp (measurable_prior a ν)).comp measurable_snd
    exact Measurable.ite ((Set.to_countable H).measurableSet.preimage (measurable_population a))
      (measurable_from_nat.comp ((measurable_count a ν).min hm)) measurable_const
  before s hs w := by simp [count_before hν a w s hs]
  dominated s w := by
    split
    · rw [Nat.abs_cast]
      exact_mod_cast min_le_right _ _
    · simp
  square := (prior_moment ha hν u).2

open Classical in
/-- For positive lifetime and mutation rates, on a tree with finitely many
pre-death root marks, the capped contribution is exactly the root count when
the population size belongs to `H`, and zero otherwise. -/
public theorem marked_value (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (H : Set ℕ)
    (hf : (prior a ν ω).Finite) (t : ℝ) :
    (marked ha hν u H).value t ω =
      if popSize a ω t ∈ H then (mutationCount a ν ω t [] : ℝ) else 0 := by
  simp only [marked, min_eq_left (count_le hf t)]

/-- With positive lifetime and mutation rates, mean above one and square
integrable offspring, the selected count is almost surely locally constant
to the right at every age for any set of population sizes. -/
public theorem marked_step (ha : 0 < a) (hν : 0 < ν) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (H : Set ℕ) :
    (marked ha hν u H).RightStep := by
  filter_upwards [local_births ha hm hk, (prior_moment ha hν u).1] with w hf hp s
  filter_upwards [population_right hf s, count_right hp s] with t he hc
  rw [marked_value ha hν u H hp, marked_value ha hν u H hp, he, hc]

/-- At positive rates, on a locally finite path with finitely many pre-death
arrivals at every potential individual, the marked total equals the finite-support
sum of mutation counts over born labels whose clone sizes belong to `H`. -/
public theorem marked_total (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (H : Set ℕ)
    (h : LocalBirths a ω) (hp : ∀ v, (prior a ν (below v ω)).Finite) (t : ℝ) :
    (marked ha hν u H).total a t ω =
      ((∑ᶠ (v : Individual) (_ : IsBorn ω v ∧ cloneSize a ω t v ∈ H),
        mutationCount a ν ω t v : ℕ) : ℝ) := by
  classical
  let S := (h t).toFinset
  let P (v : Individual) := cloneSize a ω t v ∈ H
  have he {v : Individual} (hv : mutationCount a ν ω t v ≠ 0) :
      IsBorn ω v ∧ cloneSize a ω t v ∈ H ↔ v ∈ S.filter P := by
    rw [Finset.mem_filter, show v ∈ S ↔ IsBorn ω v ∧ birthTime a ω v ≤ t from
      (h t).mem_toFinset]
    refine ⟨fun h₁ ↦ ⟨⟨h₁.1, ?_⟩, h₁.2⟩, fun h₁ ↦ ⟨h₁.1.1, h₁.2⟩⟩
    by_contra! ht
    apply hv
    rw [(relative_counts h₁.1 a ν t).2, count_before hν _ _ _ (sub_neg.mpr ht)]
  rw [Characteristic.total_eq _ h, finsum_cond_eq_sum_of_cond_iff _ he,
    Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  have hb := ((h t).mem_toFinset.mp hv).1
  obtain ⟨hc, hm⟩ := relative_counts hb a ν t
  unfold P
  rw [marked_value ha hν u H (hp v), hc, hm]

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
