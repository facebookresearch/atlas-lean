/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic

/-!
# ICE teacher feedback for incorrect invariants

An implication counterexample rules out a hypothesis containing its source but omitting its
sink. It does not assert that either state is reachable. A teacher reply adds exactly one tagged
observation to the finite sample, rules out the rejected hypothesis, and preserves all correct
hypotheses. All results use the sample predicates through their specification; none requires a
decision procedure for validity over the full target.

## Main results

- `correct_iff_forall_target`: acceptance is correctness on the entire target, not just the
  accumulated sample.
- `rejects_iff_not_correct`: the incorrect hypotheses in the concept class admit legal feedback.
- `rejects_update`: legal feedback extends the sample without excluding a correct hypothesis.
-/

@[expose] public section

namespace Cslib.ProgramSynthesis.ICE

/-- A single observation: a positive state, a negative state, or a directed implication. -/
inductive Observation (D : Type*) where
  | positive (x : D)
  | negative (x : D)
  | implication (x y : D)

namespace Observation

variable {D : Type*}

/-- Whether the observation belongs to the given positive, negative, or implication set. The
same test applies to the full target and to the accumulated sample. -/
def InTarget (o : Observation D) (P N : Set D) (R : Set (D × D)) : Prop :=
  match o with
  | .positive x => x ∈ P
  | .negative x => x ∈ N
  | .implication x y => (x, y) ∈ R

/-- A hypothesis passes a positive observation by including the state, a negative observation by
excluding it, and a directed implication by including the sink if it includes the source. -/
def Holds (o : Observation D) (H : Set D) : Prop :=
  match o with
  | .positive x => x ∈ H
  | .negative x => x ∉ H
  | .implication x y => x ∈ H → y ∈ H

/-- A legal rejecting reply is a single observation from the target that the proposal violates. -/
def Rejects (o : Observation D) (P N : Set D) (R : Set (D × D)) (H : Set D) : Prop :=
  o.InTarget P N R ∧ ¬ o.Holds H

@[simp] theorem positive_rejects {P N : Set D} {R : Set (D × D)} {H : Set D} {x : D} :
    (positive x).Rejects P N R H ↔ x ∈ P ∧ x ∉ H := Iff.rfl

@[simp] theorem negative_rejects {P N : Set D} {R : Set (D × D)} {H : Set D} {x : D} :
    (negative x).Rejects P N R H ↔ x ∈ N ∧ x ∈ H := by
  classical
  simp [Rejects, InTarget, Holds]

@[simp] theorem implication_rejects {P N : Set D} {R : Set (D × D)} {H : Set D} {x y : D} :
    (implication x y).Rejects P N R H ↔ (x, y) ∈ R ∧ x ∈ H ∧ y ∉ H := by
  classical
  simp [Rejects, InTarget, Holds]

/-- Add the observation to its sample component by singleton union. The other two components
stay unchanged. -/
def add (o : Observation D) (E C : Set D) (I : Set (D × D)) :
    Set D × Set D × Set (D × D) :=
  match o with
  | .positive x => (insert x E, C, I)
  | .negative x => (E, insert x C, I)
  | .implication x y => (E, C, insert (x, y) I)

/-- The updated sample contains precisely the old observations and the new one. -/
theorem inTarget_add_iff (o q : Observation D) (E C : Set D) (I : Set (D × D)) :
    let S := o.add E C I
    q.InTarget S.1 S.2.1 S.2.2 ↔ q.InTarget E C I ∨ q = o := by
  cases o <;> cases q <;> simp [add, InTarget, or_comm]

end Observation

section Interface

variable {D : Type*} {conceptClass : Set (Set D)} {P N : Set D} {R : Set (D × D)}
variable {correct : Set D → Prop}
variable {isSample : Set D → Set D → Set (D × D) → Prop}
variable {consistent : Set D → Set D → Set (D × D) → Set D → Prop}
variable (hcorrect : ∀ H : Set D, correct H ↔ H ∈ conceptClass ∧ P ⊆ H ∧ N ∩ H = ∅ ∧
  ∀ x y : D, (x, y) ∈ R → x ∈ H → y ∈ H)
variable (hsample : ∀ (E C : Set D) (I : Set (D × D)), isSample E C I ↔
  E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ P ∧ C ⊆ N ∧ I ⊆ R)
variable (hconsistent : ∀ (E C : Set D) (I : Set (D × D)) (H : Set D), consistent E C I H ↔
  isSample E C I ∧ H ∈ conceptClass ∧ E ⊆ H ∧ C ∩ H = ∅ ∧
    ∀ x y : D, (x, y) ∈ I → x ∈ H → y ∈ H)

private theorem conditions_iff_forall_holds {E C H : Set D} {I : Set (D × D)} :
    (E ⊆ H ∧ C ∩ H = ∅ ∧ ∀ x y : D, (x, y) ∈ I → x ∈ H → y ∈ H) ↔
      ∀ o : Observation D, o.InTarget E C I → o.Holds H := by
  constructor
  · rintro ⟨hE, hC, hI⟩ o ho
    cases o with
    | positive x => exact hE ho
    | negative x =>
      intro hx
      have hm : x ∈ C ∩ H := ⟨ho, hx⟩
      rw [hC] at hm
      exact hm
    | implication x y => exact hI x y ho
  · intro hall
    refine ⟨fun x hx => hall (.positive x) hx, Set.eq_empty_iff_forall_notMem.mpr ?_, ?_⟩
    · intro x hx
      exact hall (.negative x) hx.1 hx.2
    · intro x y hxy
      exact hall (.implication x y) hxy

include hcorrect in
/-- For a hypothesis in the concept class, passing every tagged observation from the target is
exactly acceptance. States not in the target sets are not tests. -/
theorem correct_iff_forall_target (H : Set D) :
    correct H ↔ H ∈ conceptClass ∧ ∀ o : Observation D, o.InTarget P N R → o.Holds H := by
  rw [hcorrect H, conditions_iff_forall_holds]

include hconsistent in
/-- Sample consistency checks observations only from the given finite sample. -/
theorem consistent_iff_forall_sample (E C : Set D) (I : Set (D × D)) (H : Set D) :
    consistent E C I H ↔ isSample E C I ∧ H ∈ conceptClass ∧
      ∀ o : Observation D, o.InTarget E C I → o.Holds H := by
  rw [hconsistent E C I H, conditions_iff_forall_holds]

include hcorrect in
/-- **An incorrect hypothesis admits legal ICE feedback.** For a proposal from the concept
class, incorrectness is equivalent to the existence of a tagged observation from the target
that the proposal violates. The existence result does not choose or compute a reply. -/
theorem rejects_iff_not_correct {H : Set D} (hH : H ∈ conceptClass) :
    (∃ o : Observation D, o.Rejects P N R H) ↔ ¬ correct H := by
  classical
  constructor
  · rintro ⟨o, ho, hfail⟩ hgood
    exact hfail (((correct_iff_forall_target hcorrect H).mp hgood).2 o ho)
  · intro hbad
    by_contra hno
    apply hbad
    refine (correct_iff_forall_target hcorrect H).mpr ⟨hH, fun o ho => ?_⟩
    by_contra hfail
    exact hno ⟨o, ho, hfail⟩

include hsample in
/-- The empty sample is valid for every target. -/
theorem isSample_empty : isSample ∅ ∅ ∅ :=
  (hsample ∅ ∅ ∅).mpr ⟨Set.finite_empty, Set.finite_empty, Set.finite_empty,
    Set.empty_subset _, Set.empty_subset _, Set.empty_subset _⟩

include hsample hconsistent in
/-- A hypothesis in the concept class is consistent with the empty sample. -/
theorem consistent_empty_iff (H : Set D) : consistent ∅ ∅ ∅ H ↔ H ∈ conceptClass := by
  rw [consistent_iff_forall_sample hconsistent]
  refine ⟨fun h => h.2.1, fun hH => ⟨isSample_empty hsample, hH, ?_⟩⟩
  intro o h
  cases o <;> exact False.elim h

include hsample in
/-- Adding a target observation leaves all three components finite and contained in the target. -/
theorem isSample_add {E C : Set D} {I : Set (D × D)} {o : Observation D}
    (hvalid : isSample E C I) (ho : o.InTarget P N R) :
    let S := o.add E C I
    isSample S.1 S.2.1 S.2.2 := by
  obtain ⟨hEf, hCf, hIf, hE, hC, hI⟩ := (hsample E C I).mp hvalid
  cases o with
  | positive x =>
    exact (hsample _ _ _).mpr
      ⟨hEf.insert x, hCf, hIf, Set.insert_subset ho hE, hC, hI⟩
  | negative x =>
    exact (hsample _ _ _).mpr
      ⟨hEf, hCf.insert x, hIf, hE, Set.insert_subset ho hC, hI⟩
  | implication x y =>
    exact (hsample _ _ _).mpr
      ⟨hEf, hCf, hIf.insert (x, y), hE, hC, Set.insert_subset ho hI⟩

include hcorrect hsample hconsistent in
/-- Every correct hypothesis satisfies every valid sample. -/
theorem correct_consistent {E C : Set D} {I : Set (D × D)} {H : Set D}
    (hvalid : isSample E C I) (hgood : correct H) : consistent E C I H := by
  obtain ⟨-, -, -, hE, hC, hI⟩ := (hsample E C I).mp hvalid
  obtain ⟨hH, hall⟩ := (correct_iff_forall_target hcorrect H).mp hgood
  refine (consistent_iff_forall_sample hconsistent E C I H).mpr ⟨hvalid, hH, ?_⟩
  intro o ho
  cases o with
  | positive x => exact hall (.positive x) (hE ho)
  | negative x => exact hall (.negative x) (hC ho)
  | implication x y => exact hall (.implication x y) (hI ho)

include hsample hconsistent in
/-- A hypothesis survives a legal sample update exactly when it was consistent before and passes
the added observation. -/
theorem consistent_add_iff {E C : Set D} {I : Set (D × D)} {H : Set D} {o : Observation D}
    (hvalid : isSample E C I) (ho : o.InTarget P N R) :
    let S := o.add E C I
    consistent S.1 S.2.1 S.2.2 H ↔ consistent E C I H ∧ o.Holds H := by
  let S := o.add E C I
  change consistent S.1 S.2.1 S.2.2 H ↔ _
  rw [consistent_iff_forall_sample hconsistent S.1 S.2.1 S.2.2 H,
    consistent_iff_forall_sample hconsistent E C I H]
  constructor
  · rintro ⟨-, hH, hnew⟩
    refine ⟨⟨hvalid, hH, fun q hq => ?_⟩, ?_⟩
    · exact hnew q ((o.inTarget_add_iff q E C I).mpr (Or.inl hq))
    · exact hnew o ((o.inTarget_add_iff o E C I).mpr (Or.inr rfl))
  · rintro ⟨⟨-, hH, hold⟩, hpass⟩
    refine ⟨isSample_add hsample hvalid ho, hH, fun q hq => ?_⟩
    rcases (o.inTarget_add_iff q E C I).mp hq with hq | rfl
    · exact hold q hq
    · exact hpass

include hconsistent in
/-- A consistent proposal cannot be rejected by repeating an observation already in the sample. -/
theorem not_in_sample_of_rejects {E C : Set D} {I : Set (D × D)} {H : Set D} {o : Observation D}
    (hcons : consistent E C I H) (hbad : o.Rejects P N R H) : ¬ o.InTarget E C I :=
  fun ho => hbad.2 (((consistent_iff_forall_sample hconsistent E C I H).mp hcons).2.2 o ho)

include hcorrect hsample hconsistent in
/-- **Legal ICE feedback rules out the rejected proposal and retains every correct hypothesis.**
Inserting the reply preserves sample validity. A consistent proposal can be rejected only by
adding an observation absent from the old sample. -/
theorem rejects_update {E C : Set D} {I : Set (D × D)} {H : Set D} {o : Observation D}
    (hvalid : isSample E C I) (hbad : o.Rejects P N R H) :
    let S := o.add E C I
    isSample S.1 S.2.1 S.2.2 ∧ ¬ consistent S.1 S.2.1 S.2.2 H ∧
      (∀ K, correct K → consistent S.1 S.2.1 S.2.2 K) ∧
      (consistent E C I H → ¬ o.InTarget E C I) := by
  have hv := isSample_add hsample hvalid hbad.1
  exact ⟨hv, fun hc => hbad.2 ((consistent_add_iff hsample hconsistent hvalid hbad.1).mp hc).2,
    fun _ => correct_consistent hcorrect hsample hconsistent hv,
    fun hc => not_in_sample_of_rejects hconsistent hc hbad⟩

end Interface

end Cslib.ProgramSynthesis.ICE
