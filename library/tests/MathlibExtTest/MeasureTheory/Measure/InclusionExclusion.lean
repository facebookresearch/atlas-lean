/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.InclusionExclusion
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.FinCases

/-!
# Tests for exactly `g` of finitely many events

The counting measure on `Fin 3`, written as a sum of three point masses, and the events
`{0, 2}` and `{1, 2}` exercise the formula: exactly one event holds at `0` and `1`, both hold
at `2`, so the measures of exactly zero, one, two and three events are `0`, `2`, `1` and `0`. The
formula is evaluated term by term for each count and checked against direct computations; two
negative checks show that the binomial weights matter (the plain alternating sum of the
intersections gives `3`, not `2`) and that exactly one event is not at least one event.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.Measure.InclusionExclusion

/-- The formula restates with the exact public signature. -/
example {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : κ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (g : ℕ) :
    μ.real {ω | {i | ω ∈ A i}.ncard = g} =
      ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
        (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) * μ.real (⋂ i ∈ J, A i) :=
  measureReal_setOf_ncard_eq μ A hA g

/-- **Counting measure on three points.** The sum of the point masses at `0`, `1` and `2`. -/
noncomputable def count3 : Measure (Fin 3) := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2

/-- **Two test events.** The events `{0, 2}` and `{1, 2}` of `Fin 3`. -/
def events : Fin 2 → Set (Fin 3) := ![{0, 2}, {1, 2}]

instance : IsFiniteMeasure count3 := by
  unfold count3; infer_instance

private lemma measurableSet_events (i : Fin 2) : MeasurableSet (events i) :=
  MeasurableSet.of_discrete

private lemma hits_zero : {i | (0 : Fin 3) ∈ events i} = {0} := by
  ext i; fin_cases i <;> simp [events]

private lemma hits_one : {i | (1 : Fin 3) ∈ events i} = {1} := by
  ext i; fin_cases i <;> simp [events]

private lemma hits_two : {i | (2 : Fin 3) ∈ events i} = univ := by
  ext i; fin_cases i <;> simp [events]

private lemma setOf_ncard_eq (g : ℕ) : {ω | {i | ω ∈ events i}.ncard = g} =
    (if 1 = g then {0, 1} else ∅) ∪ (if 2 = g then {2} else ∅) := by
  ext ω
  fin_cases ω
  · simp only [Fin.zero_eta, mem_ofPred_eq, hits_zero, ncard_singleton]
    split_ifs <;> simp_all
  · simp only [Fin.mk_one, mem_ofPred_eq, hits_one, ncard_singleton]
    split_ifs <;> simp_all
  · simp only [Fin.reduceFinMk, mem_ofPred_eq, hits_two, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    split_ifs <;> simp_all

private lemma inter_empty : ⋂ i ∈ (∅ : Finset (Fin 2)), events i = univ := by simp

private lemma inter_zero : ⋂ i ∈ ({0} : Finset (Fin 2)), events i = {0, 2} := by
  simp [events]

private lemma inter_one : ⋂ i ∈ ({1} : Finset (Fin 2)), events i = {1, 2} := by
  simp [events]

private lemma inter_zero_one : ⋂ i ∈ ({0, 1} : Finset (Fin 2)), events i = {2} := by
  ext ω; fin_cases ω <;> simp [events]

private lemma count3_univ : count3.real univ = 3 := by
  simp [count3, measureReal_def]; norm_num

private lemma count3_zero_two : count3.real {0, 2} = 2 := by
  simp [count3, measureReal_def, one_add_one_eq_two]

private lemma count3_one_two : count3.real {1, 2} = 2 := by
  simp [count3, measureReal_def, one_add_one_eq_two]

private lemma count3_two : count3.real {2} = 1 := by
  simp [count3, measureReal_def]

/-- Direct computation: exactly one event holds at the two points `0` and `1`. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 1} = 2 := by
  rw [setOf_ncard_eq]
  simp [count3, measureReal_def, one_add_one_eq_two]

/-- Direct computation: both events hold at the single point `2`. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 2} = 1 := by
  rw [setOf_ncard_eq]
  simp [count3, measureReal_def]

/-- Through the formula: exactly one event, $|A_0| + |A_1| - 2 |A_0 \cap A_1| = 2$. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 1} = 2 := by
  rw [measureReal_setOf_ncard_eq count3 events measurableSet_events,
    show (Finset.univ : Finset (Fin 2)).powerset.filter (fun J => 1 ≤ J.card) =
      {{0}, {1}, {0, 1}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    inter_zero, inter_one, inter_zero_one, count3_zero_two, count3_one_two, count3_two]
  norm_num

/-- Through the formula: exactly two events, $|A_0 \cap A_1| = 1$. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 2} = 1 := by
  rw [measureReal_setOf_ncard_eq count3 events measurableSet_events,
    show (Finset.univ : Finset (Fin 2)).powerset.filter (fun J => 2 ≤ J.card) =
      {{0, 1}} by decide]
  rw [Finset.sum_singleton, inter_zero_one, count3_two]
  norm_num

/-- Through the formula: no event, $3 - |A_0| - |A_1| + |A_0 \cap A_1| = 0$, the empty
intersection being the whole space. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 0} = 0 := by
  rw [measureReal_setOf_ncard_eq count3 events measurableSet_events,
    show (Finset.univ : Finset (Fin 2)).powerset.filter (fun J => 0 ≤ J.card) =
      {∅, {0}, {1}, {0, 1}} by decide]
  rw [Finset.sum_insert (by decide), inter_empty, count3_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    inter_zero, inter_one, inter_zero_one, count3_zero_two, count3_one_two, count3_two]
  norm_num

/-- Through the formula: more events than there are give an empty sum. -/
example : count3.real {ω | {i | ω ∈ events i}.ncard = 3} = 0 := by
  rw [measureReal_setOf_ncard_eq count3 events measurableSet_events,
    show (Finset.univ : Finset (Fin 2)).powerset.filter (fun J => 3 ≤ J.card) = ∅ by decide]
  simp

/-- The binomial weights matter: the plain alternating sum of the intersections over the
nonempty `J` is $|A_0| + |A_1| - |A_0 \cap A_1| = 3$, not the measure `2` of exactly one event. -/
example : ∑ J ∈ (Finset.univ : Finset (Fin 2)).powerset with 1 ≤ J.card,
    (-1 : ℝ) ^ (J.card - 1) * count3.real (⋂ i ∈ J, events i) = 3 := by
  rw [show (Finset.univ : Finset (Fin 2)).powerset.filter (fun J => 1 ≤ J.card) =
      {{0}, {1}, {0, 1}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    inter_zero, inter_one, inter_zero_one, count3_zero_two, count3_one_two, count3_two]
  norm_num

/-- Exactly one event is not at least one event: the union has measure `3`. -/
example : count3.real (events 0 ∪ events 1) = 3 := by
  have : events 0 ∪ events 1 = univ := by
    ext ω; fin_cases ω <;> simp [events]
  rw [this, count3_univ]

end MathlibExtTest.MeasureTheory.Measure.InclusionExclusion

end
