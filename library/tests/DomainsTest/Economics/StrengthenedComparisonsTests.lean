/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StrengthenedComparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for strengthened sufficiency, martingale and Lehmann comparisons

On `Ω = Bool` with asymmetric full-support prior `μ true = 1/3`, `μ false = 2/3`:

1. `π_full` (reveals the state) vs `π_triv`: all four parts hold and `π_full` dominates `π_triv`
   under `O`, `B̄`, `S`, `M`, `B`.
2. `π_triv` vs `π_split` (splits `[0, 1]` into `[0, 1/3]` and `(1/3, 1]` with identical
   posterior `μ`): `S π_triv π_split` and `M π_split π_triv` hold,
   while `¬ O π_triv π_split`,
   showing strict inclusion `O ⊊ S` and that `π_triv` does not strongly dominate `π_split` in
   Lehmann's class.
3. Belief coarsening collapses `π_split` to `Signal.trivial Bool`.
4. `π_triv` is not sufficient for `π_full` (and does not reveal-or-refine or martingale-dominate
   it), witnessing non-triviality of the equivalence.
-/

namespace DomainsTest.Economics.StrengthenedComparisons

open Domains.Economics.SignalStrengthening
open MathlibExt.Economics.StrengthenedComparisonsWanted
open MeasureTheory
open scoped Set

private noncomputable def μAsym : Bool → ℝ
  | true => 1 / 3
  | false => 2 / 3

private lemma μAsym_pos : ∀ ω : Bool, 0 < μAsym ω := by
  intro ω; cases ω <;> norm_num [μAsym]

private lemma μAsym_sum : ∑ ω : Bool, μAsym ω = 1 := by
  simp [μAsym]; norm_num

private noncomputable def fullTrue : Set (Bool × ℝ) := {true} ×ˢ Set.Icc (0 : ℝ) 1
private noncomputable def fullFalse : Set (Bool × ℝ) := {false} ×ˢ Set.Icc (0 : ℝ) 1
private noncomputable def trivSet : Set (Bool × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) 1
private noncomputable def splitA : Set (Bool × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 3)
private noncomputable def splitB : Set (Bool × ℝ) := Set.univ ×ˢ Set.Ioc (1 / 3 : ℝ) 1

private lemma volume_real_unit_Icc : volume.real {x : ℝ | 0 ≤ x ∧ x ≤ 1} = 1 := by
  change volume.real (Set.Icc (0 : ℝ) 1) = 1
  rw [Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

private lemma volume_real_splitA : volume.real {x : ℝ | 0 ≤ x ∧ x ≤ 1 / 3} = 1 / 3 := by
  change volume.real (Set.Icc (0 : ℝ) (1 / 3)) = 1 / 3
  rw [Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

private lemma volume_real_splitB : volume.real {x : ℝ | 1 / 3 < x ∧ x ≤ 1} = 2 / 3 := by
  change volume.real (Set.Ioc (1 / 3 : ℝ) 1) = 2 / 3
  rw [Real.volume_real_Ioc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)]
  norm_num

private lemma section_fullTrue (ω : Bool) :
    sectionProbability Bool fullTrue ω = if ω = true then 1 else 0 := by
  cases ω
  · simp [sectionProbability, fullTrue, Measure.real]
  · simp only [↓reduceIte]
    change volume.real {x : ℝ | (true, x) ∈ fullTrue} = 1
    simp only [fullTrue, Set.mem_prod, Set.mem_singleton_iff, true_and, Set.mem_Icc]
    exact volume_real_unit_Icc

private lemma section_fullFalse (ω : Bool) :
    sectionProbability Bool fullFalse ω = if ω = false then 1 else 0 := by
  cases ω
  · simp only [↓reduceIte]
    change volume.real {x : ℝ | (false, x) ∈ fullFalse} = 1
    simp only [fullFalse, Set.mem_prod, Set.mem_singleton_iff, true_and, Set.mem_Icc]
    exact volume_real_unit_Icc
  · simp [sectionProbability, fullFalse, Measure.real]

private lemma section_trivSet (ω : Bool) : sectionProbability Bool trivSet ω = 1 := by
  change volume.real {x : ℝ | (ω, x) ∈ trivSet} = 1
  simp only [trivSet, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
  exact volume_real_unit_Icc

private lemma section_splitA (ω : Bool) : sectionProbability Bool splitA ω = 1 / 3 := by
  change volume.real {x : ℝ | (ω, x) ∈ splitA} = 1 / 3
  simp only [splitA, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
  exact volume_real_splitA

private lemma section_splitB (ω : Bool) : sectionProbability Bool splitB ω = 2 / 3 := by
  change volume.real {x : ℝ | (ω, x) ∈ splitB} = 2 / 3
  simp only [splitB, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc]
  exact volume_real_splitB

private lemma event_fullTrue : eventProbability Bool μAsym fullTrue = 1 / 3 := by
  simp [eventProbability, section_fullTrue, μAsym]

private lemma event_fullFalse : eventProbability Bool μAsym fullFalse = 2 / 3 := by
  simp [eventProbability, section_fullFalse, μAsym]

private lemma event_trivSet : eventProbability Bool μAsym trivSet = 1 := by
  simp [eventProbability, section_trivSet, μAsym]; norm_num

private lemma event_splitA : eventProbability Bool μAsym splitA = 1 / 3 := by
  simp [eventProbability, section_splitA, μAsym]; norm_num

private lemma event_splitB : eventProbability Bool μAsym splitB = 2 / 3 := by
  simp [eventProbability, section_splitB, μAsym]; norm_num

private noncomputable def πFull : Signal Bool where
  realizations := {fullTrue, fullFalse}
  nonempty := ⟨fullTrue, by simp⟩
  mem_subset := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Set.prod_mono (Set.subset_univ _) le_rfl
    · exact Set.prod_mono (Set.subset_univ _) le_rfl
  mem_nonempty := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨(true, 0), by simp [fullTrue]⟩
    · exact ⟨(false, 0), by simp [fullFalse]⟩
  mem_measurable := by
    intro s hs ω
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> cases ω
    · have : {x : ℝ | (false, x) ∈ fullTrue} = ∅ := by ext x; simp [fullTrue]
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
    · have : {x : ℝ | (true, x) ∈ fullTrue} = Set.Icc (0 : ℝ) 1 := by ext x; simp [fullTrue]
      rw [this]; exact measurableSet_Icc.nullMeasurableSet
    · have : {x : ℝ | (false, x) ∈ fullFalse} = Set.Icc (0 : ℝ) 1 := by
        ext x; simp [fullFalse]
      rw [this]; exact measurableSet_Icc.nullMeasurableSet
    · have : {x : ℝ | (true, x) ∈ fullFalse} = ∅ := by ext x; simp [fullFalse]
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  pairwise_disjoint := by
    intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]; rintro ⟨ω, x⟩ h1 h2
      simp only [fullTrue, fullFalse, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      exact Bool.false_ne_true (h2.1.symm.trans h1.1)
    · rw [Set.disjoint_left]; rintro ⟨ω, x⟩ h1 h2
      simp only [fullTrue, fullFalse, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      exact Bool.false_ne_true (h1.1.symm.trans h2.1)
    · exact (hne rfl).elim
  covers := by
    ext ⟨ω, x⟩
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      Set.mem_prod, Set.mem_univ, true_and, fullTrue, fullFalse]
    cases ω <;> simp

private noncomputable def πSplit : Signal Bool where
  realizations := {splitA, splitB}
  nonempty := ⟨splitA, by simp⟩
  mem_subset := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rintro ⟨ω, x⟩ ⟨-, hx1, hx2⟩
      exact ⟨Set.mem_univ _, hx1, by linarith⟩
    · rintro ⟨ω, x⟩ ⟨-, hx1, hx2⟩
      exact ⟨Set.mem_univ _, by linarith, hx2⟩
  mem_nonempty := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨(true, 0), by simp [splitA]⟩
    · exact ⟨(true, 1), by simp [splitB]; norm_num⟩
  mem_measurable := by
    intro s hs ω
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have : {x : ℝ | (ω, x) ∈ splitA} = Set.Icc (0 : ℝ) (1 / 3) := by ext x; simp [splitA]
      rw [this]; exact measurableSet_Icc.nullMeasurableSet
    · have : {x : ℝ | (ω, x) ∈ splitB} = Set.Ioc (1 / 3 : ℝ) 1 := by ext x; simp [splitB]
      rw [this]; exact measurableSet_Ioc.nullMeasurableSet
  pairwise_disjoint := by
    intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]; rintro ⟨ω, x⟩ ⟨-, _, h1⟩ ⟨-, h2, _⟩; linarith
    · rw [Set.disjoint_left]; rintro ⟨ω, x⟩ ⟨-, h1, _⟩ ⟨-, _, h2⟩; linarith
    · exact (hne rfl).elim
  covers := by
    ext ⟨ω, x⟩
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
    constructor
    · rintro ⟨_, rfl | rfl, hmem⟩
      · exact ⟨hmem.2.1, by linarith [hmem.2.2]⟩
      · exact ⟨by linarith [hmem.2.1], hmem.2.2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ 1 / 3
      · exact ⟨splitA, Or.inl rfl, ⟨trivial, h1, hx⟩⟩
      · exact ⟨splitB, Or.inr rfl, ⟨trivial, lt_of_not_ge hx, h2⟩⟩

private lemma splitA_posterior : posterior Bool μAsym splitA = μAsym := by
  funext ω
  simp [posterior, section_splitA ω, event_splitA]

private lemma splitB_posterior : posterior Bool μAsym splitB = μAsym := by
  funext ω
  simp [posterior, section_splitB ω, event_splitB]

private lemma trivial_posterior : posterior Bool μAsym trivSet = μAsym := by
  funext ω
  simp [posterior, section_trivSet ω, event_trivSet]

private lemma splitA_ne_splitB : splitA ≠ splitB := by
  intro heq
  have : (true, (0 : ℝ)) ∈ splitB := heq ▸ (by simp [splitA] : (true, (0 : ℝ)) ∈ splitA)
  simp [splitB] at this
  linarith

private lemma signal_ext {π₁ π₂ : Signal Bool} (h : π₁.realizations = π₂.realizations) :
    π₁ = π₂ := by
  cases π₁
  cases π₂
  simpa using h

private lemma coarsening_split_eq_trivial :
    Signal.beliefCoarsening Bool μAsym πSplit = Signal.trivial Bool := by
  classical
  apply signal_ext
  ext u
  simp only [Signal.beliefCoarsening, Signal.trivial, πSplit, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  have hpool : ∀ s ∈ ({splitA, splitB} : Finset (Set (Bool × ℝ))),
      beliefPool Bool μAsym πSplit s = trivSet := by
    intro s hs
    have hps : posterior Bool μAsym s = μAsym := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact splitA_posterior
      · exact splitB_posterior
    ext ⟨ω, x⟩
    simp only [beliefPool, πSplit, Set.mem_iUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, exists_prop, hps,
      trivSet, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨rfl | rfl, -⟩, hx⟩
      · exact ⟨hx.2.1, by linarith [hx.2.2]⟩
      · exact ⟨by linarith [hx.2.1], hx.2.2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ 1 / 3
      · exact ⟨splitA, ⟨Or.inl rfl, splitA_posterior⟩, ⟨trivial, h1, hx⟩⟩
      · exact ⟨splitB, ⟨Or.inr rfl, splitB_posterior⟩, ⟨trivial, lt_of_not_ge hx, h2⟩⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hpool s (by simpa using hs)
  · rintro rfl
    exact ⟨splitA, Or.inl rfl, hpool splitA (by simp)⟩

private lemma trivSet_inter_splitA : trivSet ∩ splitA = splitA := by
  ext ⟨ω, x⟩
  simp only [Set.mem_inter_iff, trivSet, splitA, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h⟩⟩

private lemma trivSet_inter_splitB : trivSet ∩ splitB = splitB := by
  ext ⟨ω, x⟩
  simp only [Set.mem_inter_iff, trivSet, splitB, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_Icc, Set.mem_Ioc]
  exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], h.2⟩, h⟩⟩

private lemma trivSet_sdiff_splitA : trivSet \ splitA = splitB := by
  ext ⟨ω, x⟩
  simp only [Set.mem_sdiff, trivSet, splitA, splitB, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨lt_of_not_ge (fun hx => h3 ⟨h1, hx⟩), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, fun ⟨_, hx⟩ => by linarith⟩

private lemma trivSet_sdiff_splitB : trivSet \ splitB = splitA := by
  ext ⟨ω, x⟩
  simp only [Set.mem_sdiff, trivSet, splitA, splitB, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_of_not_gt (fun hx => h3 ⟨hx, h2⟩)⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, fun ⟨hx, _⟩ => by linarith⟩

private lemma join_trivial_split :
    Signal.join Bool (Signal.trivial Bool) πSplit = πSplit := by
  apply signal_ext
  ext u
  simp only [Signal.join, Signal.trivial, joinRealizations, πSplit, Finset.mem_filter,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  change (∃ p ∈ ({trivSet} : Finset _).product ({splitA, splitB} : Finset _),
    p.1 ∩ p.2 = u) ∧
    u.Nonempty ↔ u = splitA ∨ u = splitB
  constructor
  · rintro ⟨⟨⟨s, t⟩, hmem, rfl⟩, -⟩
    have hmem' := Finset.mem_product.mp hmem
    simp only [Finset.mem_singleton, Finset.mem_insert] at hmem'
    rcases hmem' with ⟨rfl, rfl | rfl⟩
    · exact Or.inl trivSet_inter_splitA
    · exact Or.inr trivSet_inter_splitB
  · rintro (rfl | rfl)
    · refine ⟨⟨(trivSet, splitA), Finset.mem_product.mpr ⟨by simp, by simp⟩,
        trivSet_inter_splitA⟩, ⟨(true, 0), by simp [splitA]⟩⟩
    · refine ⟨⟨(trivSet, splitB), Finset.mem_product.mpr ⟨by simp, by simp⟩,
        trivSet_inter_splitB⟩, ⟨(true, 1), by simp [splitB]; norm_num⟩⟩

private lemma join_trivial_self :
    Signal.join Bool (Signal.trivial Bool) (Signal.trivial Bool) = Signal.trivial Bool := by
  apply signal_ext
  ext u
  simp only [Signal.join, Signal.trivial, joinRealizations, Finset.mem_filter,
    Finset.mem_image, Finset.mem_singleton]
  change (∃ p ∈ ({trivSet} : Finset _).product ({trivSet} : Finset _), p.1 ∩ p.2 = u) ∧
    u.Nonempty ↔ u = trivSet
  constructor
  · rintro ⟨⟨⟨s, t⟩, hmem, rfl⟩, -⟩
    have hmem' := Finset.mem_product.mp hmem
    simp only [Finset.mem_singleton] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    exact Set.inter_self _
  · rintro rfl
    exact ⟨⟨(trivSet, trivSet), Finset.mem_product.mpr ⟨by simp, by simp⟩,
      Set.inter_self _⟩, ⟨(true, 0), by simp [trivSet]⟩⟩

private lemma not_revealOrRefine_trivial_of_split {π : Signal Bool}
    (hsing : ∀ s ∈ π.realizations,
      0 < eventProbability Bool μAsym (trivSet \ s)) :
    ¬ revealOrRefine Bool μAsym (Signal.trivial Bool) π := by
  intro hO
  have hposT : 0 < eventProbability Bool μAsym trivSet := by rw [event_trivSet]; norm_num
  rcases hO trivSet (by simp [Signal.trivial, trivSet]) hposT with hsub | ⟨s', hs', hz⟩
  · have ht : true ∈ {ω : Bool | 0 < sectionProbability Bool trivSet ω} := by
      simp [section_trivSet]
    have hf : false ∈ {ω : Bool | 0 < sectionProbability Bool trivSet ω} := by
      simp [section_trivSet]
    exact Bool.false_ne_true (hsub hf ht)
  · exact (lt_irrefl 0) (hz ▸ hsing s' hs')

-- `π_split` coarsens to the trivial signal under `μAsym`.
example : Signal.beliefCoarsening Bool μAsym πSplit = Signal.trivial Bool :=
  coarsening_split_eq_trivial

-- Strict separation `O ⊊ S`: `π_triv` is sufficient for `π_split` and `π_split`
-- martingale-dominates `π_triv`, yet `π_triv` does not reveal-or-refine `π_split` and
-- does not strongly dominate `π_split` in Lehmann's class.
example :
    sufficient Bool μAsym (Signal.trivial Bool) πSplit ∧
    martingaleDominates Bool πSplit (Signal.trivial Bool) ∧
    ¬ revealOrRefine Bool μAsym (Signal.trivial Bool) πSplit ∧
    ¬ strengthening Bool (valueDominates Bool μAsym (lehmannClass Bool (· ≤ ·)))
        (Signal.trivial Bool) πSplit := by
  have hmain := strengthenedComparisons_coincide Bool μAsym μAsym_pos μAsym_sum
  have hbe : blackwellEquivalent Bool μAsym
      (Signal.join Bool (Signal.trivial Bool) πSplit) (Signal.trivial Bool) := by
    rw [join_trivial_split]
    unfold blackwellEquivalent experiment
    simp only [πSplit, Signal.trivial, Finset.sum_singleton]
    rw [Finset.sum_pair splitA_ne_splitB]
    change Finsupp.single (posterior Bool μAsym splitA) (eventProbability Bool μAsym splitA) +
        Finsupp.single (posterior Bool μAsym splitB) (eventProbability Bool μAsym splitB) =
      Finsupp.single (posterior Bool μAsym trivSet) (eventProbability Bool μAsym trivSet)
    rw [splitA_posterior, splitB_posterior, trivial_posterior,
      event_splitA, event_splitB, event_trivSet, ← Finsupp.single_add]
    norm_num
  have hsuff : sufficient Bool μAsym (Signal.trivial Bool) πSplit :=
    (hmain.1 (Signal.trivial Bool) πSplit).mpr hbe
  have hmart : martingaleDominates Bool πSplit (Signal.trivial Bool) := by
    rw [hmain.2.2.2 πSplit (Signal.trivial Bool), coarsening_split_eq_trivial]
    exact (hmain.1 (Signal.trivial Bool) (Signal.trivial Bool)).mpr (by
      unfold blackwellEquivalent
      rw [join_trivial_self])
  have hnotO : ¬ revealOrRefine Bool μAsym (Signal.trivial Bool) πSplit := by
    refine not_revealOrRefine_trivial_of_split ?_
    intro s hs
    simp only [πSplit, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [trivSet_sdiff_splitA, event_splitB]; norm_num
    · rw [trivSet_sdiff_splitB, event_splitA]; norm_num
  have hle_lin : IsLinearOrder Bool (· ≤ ·) :=
    { refl := le_refl, trans := fun _ _ _ => le_trans, antisymm := fun _ _ => le_antisymm,
      total := le_total }
  have hnotL : ¬ strengthening Bool (valueDominates Bool μAsym (lehmannClass Bool (· ≤ ·)))
      (Signal.trivial Bool) πSplit := by
    rw [hmain.2.2.1.2.2.2.2.2 (· ≤ ·) hle_lin]
    exact hnotO
  exact ⟨hsuff, hmart, hnotO, hnotL⟩

-- Non-triviality: `π_full` reveals-or-refines `π_triv` and hence dominates under `B̄`, `S`, `M`,
-- `B`, while `π_triv` does not reveal-or-refine `π_full`.
example :
    revealOrRefine Bool μAsym πFull (Signal.trivial Bool) ∧
    blackwellDominates Bool μAsym πFull (Signal.trivial Bool) ∧
    ¬ revealOrRefine Bool μAsym (Signal.trivial Bool) πFull := by
  have hmain := strengthenedComparisons_coincide Bool μAsym μAsym_pos μAsym_sum
  have hO : revealOrRefine Bool μAsym πFull (Signal.trivial Bool) := by
    intro s hs _
    simp only [πFull, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · left; intro ω₁ h₁ ω₂ h₂
      cases ω₁ <;> cases ω₂ <;> simp [section_fullTrue] at h₁ h₂ ⊢
    · left; intro ω₁ h₁ ω₂ h₂
      cases ω₁ <;> cases ω₂ <;> simp [section_fullFalse] at h₁ h₂ ⊢
  have hB : blackwellDominates Bool μAsym πFull (Signal.trivial Bool) :=
    hmain.2.1.2.2.2 _ _ (hmain.2.1.2.2.1 _ _ (hmain.2.1.2.1 _ _ (hmain.2.1.1 _ _ hO)))
  have hnotO : ¬ revealOrRefine Bool μAsym (Signal.trivial Bool) πFull := by
    refine not_revealOrRefine_trivial_of_split ?_
    intro s hs
    simp only [πFull, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have : trivSet \ fullTrue = fullFalse := by
        ext ⟨ω, x⟩; cases ω <;> simp [trivSet, fullTrue, fullFalse]
      rw [this, event_fullFalse]; norm_num
    · have : trivSet \ fullFalse = fullTrue := by
        ext ⟨ω, x⟩; cases ω <;> simp [trivSet, fullTrue, fullFalse]
      rw [this, event_fullTrue]; norm_num
  exact ⟨hO, hB, hnotO⟩

end DomainsTest.Economics.StrengthenedComparisons
