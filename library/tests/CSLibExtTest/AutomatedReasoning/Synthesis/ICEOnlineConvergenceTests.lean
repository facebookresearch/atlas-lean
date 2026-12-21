/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Synthesis.ICEFiniteConvergence

/-! # Boundary cases for ICE feedback and finite-class convergence -/

open Cslib.ProgramSynthesis.ICE
private abbrev sourceOnly : Set Bool := {false}
private abbrev bothStates : Set Bool := Set.univ
open Classical in
private noncomputable def hypotheses : Finset (Set Bool) := {sourceOnly, bothStates}

private theorem sourceOnly_ne_bothStates : sourceOnly ≠ bothStates := by
  intro h
  have hm : true ∈ sourceOnly := h.symm ▸ Set.mem_univ true
  simp at hm

/-- The positive and negative tags update their own components, not the implication set. -/
example (x : Bool) (E C : Set Bool) (I : Set (Bool × Bool)) :
    (Observation.positive x).add E C I = (insert x E, C, I) ∧
      (Observation.negative x).add E C I = (E, insert x C, I) := ⟨rfl, rfl⟩

section FiniteClass

variable {R : Set (Bool × Bool)} {correct : Set Bool → Prop}
variable {isSample : Set Bool → Set Bool → Set (Bool × Bool) → Prop}
variable {consistent : Set Bool → Set Bool → Set (Bool × Bool) → Set Bool → Prop}
variable (hcorrect : ∀ H : Set Bool, correct H ↔ H ∈ (↑hypotheses : Set (Set Bool)) ∧
  (∅ : Set Bool) ⊆ H ∧ ∅ ∩ H = ∅ ∧ ∀ x y : Bool, (x, y) ∈ R → x ∈ H → y ∈ H)
variable (hsample : ∀ (E C : Set Bool) (I : Set (Bool × Bool)), isSample E C I ↔
  E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ (∅ : Set Bool) ∧ C ⊆ ∅ ∧ I ⊆ R)
variable (hconsistent : ∀ (E C : Set Bool) (I : Set (Bool × Bool)) (H : Set Bool),
  consistent E C I H ↔ isSample E C I ∧ H ∈ (↑hypotheses : Set (Set Bool)) ∧
    E ⊆ H ∧ C ∩ H = ∅ ∧ ∀ x y : Bool, (x, y) ∈ I → x ∈ H → y ∈ H)

include hcorrect hsample hconsistent in
/-- With no target constraints, the two hypotheses are both accepted on the first proposal. -/
example (hR : R = ∅) :
    hypotheses.card - (correctHypotheses hypotheses correct).card = 0 ∧
      ∀ H ∈ versionSpace hypotheses consistent (∅, ∅, ∅), correct H := by
  classical
  have hgood : correctHypotheses hypotheses correct = hypotheses := by
    ext H
    rw [mem_correctHypotheses]
    refine ⟨And.left, fun hm => ⟨hm, (hcorrect H).mpr ⟨hm, Set.empty_subset _, by simp, ?_⟩⟩⟩
    rw [hR]
    simp
  have hreal : (correctHypotheses hypotheses correct).Nonempty := by
    rw [hgood]
    exact ⟨sourceOnly, by simp [hypotheses]⟩
  have htrace : RejectionTrace hypotheses ∅ ∅ R consistent (∅, ∅, ∅) [] (∅, ∅, ∅) := .nil
  obtain ⟨-, -, -, -, -, -, -, hlast⟩ :=
    finite_convergence hcorrect hsample hconsistent hreal htrace
  have hbound : hypotheses.card - (correctHypotheses hypotheses correct).card = 0 := by
    simp [hgood]
  refine ⟨hbound, hlast ?_⟩
  simp [hbound]

include hcorrect hsample hconsistent in
/-- One directed implication refutes the source-only proposal. The two positive/negative
components stay empty, the correct hypothesis survives, and the exact one-rejection budget
is attained. -/
example (hR : R = {(false, true)}) :
    let S : Set Bool × Set Bool × Set (Bool × Bool) := (∅, ∅, {(false, true)})
    RejectionTrace hypotheses ∅ ∅ R consistent (∅, ∅, ∅) [sourceOnly] S ∧
      hypotheses.card - (correctHypotheses hypotheses correct).card = 1 ∧
      sourceOnly ∉ versionSpace hypotheses consistent S ∧
      bothStates ∈ versionSpace hypotheses consistent S ∧
      ∀ H ∈ versionSpace hypotheses consistent S,
        correct H ∧ 2 ≤ hypotheses.card - (correctHypotheses hypotheses correct).card + 1 := by
  classical
  have hs : sourceOnly ∈ hypotheses := by simp [hypotheses]
  have hb : bothStates ∈ hypotheses := by simp [hypotheses]
  have ho : (Observation.implication false true).Rejects ∅ ∅ R sourceOnly :=
    Observation.implication_rejects.mpr ⟨by simp [hR], by simp, by simp⟩
  have hbad : ¬ correct sourceOnly := (rejects_iff_not_correct hcorrect hs).mp ⟨_, ho⟩
  have hgood : correct bothStates :=
    (hcorrect _).mpr ⟨hb, Set.empty_subset _, by simp, fun _ _ _ _ => Set.mem_univ _⟩
  have hexact : correctHypotheses hypotheses correct = {bothStates} := by
    ext K
    rw [mem_correctHypotheses, Finset.mem_singleton]
    constructor
    · rintro ⟨hK, hg⟩
      have hcases : K = sourceOnly ∨ K = bothStates := by simpa [hypotheses] using hK
      rcases hcases with rfl | rfl
      · exact (hbad hg).elim
      · rfl
    · rintro rfl
      exact ⟨hb, hgood⟩
  have hbound : hypotheses.card - (correctHypotheses hypotheses correct).card = 1 := by
    have hnot : sourceOnly ∉ ({bothStates} : Finset (Set Bool)) :=
      fun h => sourceOnly_ne_bothStates (Finset.mem_singleton.mp h)
    rw [hexact, hypotheses, Finset.card_insert_of_notMem hnot, Finset.card_singleton]
  have hcs : consistent ∅ ∅ ∅ sourceOnly := (consistent_empty_iff hsample hconsistent _).mpr hs
  have h0 : RejectionTrace hypotheses ∅ ∅ R consistent (∅, ∅, ∅) [] (∅, ∅, ∅) := .nil
  let S : Set Bool × Set Bool × Set (Bool × Bool) := (∅, ∅, {(false, true)})
  have htrace : RejectionTrace hypotheses ∅ ∅ R consistent (∅, ∅, ∅) [sourceOnly] S := by
    simpa [S, Observation.add] using h0.step hs hcs ho
  have hgoodMem : bothStates ∈ correctHypotheses hypotheses correct :=
    mem_correctHypotheses.mpr ⟨hb, hgood⟩
  obtain ⟨hsub, -, -, hgone, -, -, -, hlast⟩ :=
    finite_convergence hcorrect hsample hconsistent ⟨bothStates, hgoodMem⟩ htrace
  refine ⟨htrace, hbound, hgone sourceOnly (by simp), hsub hgoodMem, ?_⟩
  intro H hm
  exact ⟨hlast (by simp [hbound]) H hm, by simp [hbound]⟩

end FiniteClass
