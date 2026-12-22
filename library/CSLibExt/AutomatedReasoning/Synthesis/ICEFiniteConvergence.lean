/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.Synthesis.ICETeacher
public import Mathlib.Data.Finset.Card

/-!
# Finite-class convergence of a consistent ICE learner

The hypothesis class is finite, but the state domain and the target sets need not be finite.
Every legal rejection removes the chosen hypothesis from the version space, retains all correct
hypotheses, and leaves a strictly smaller number of incorrect consistent hypotheses.
For a realizable class this gives a progress alternative after every trace prefix: any
consistent proposal is either accepted or has a legal rejection extending that prefix.
The bound counts rejections and proposals, not solver work. No strategy for either the
learner or the teacher is fixed.

## Main results

- `versionSpace_after_rejection`: one legal rejection preserves correct hypotheses and removes
  the rejected proposal, without reviving any removed proposal.
- `finite_convergence`: every legal prefix from the empty sample leaves a feasible next choice;
  there are at most `|class| - |correct hypotheses|` rejections and one more proposal counting
  the accepted one.
- `no_unbounded_rejection_traces`: there cannot be legal prefixes of unbounded length.
-/

@[expose] public section

namespace Cslib.ProgramSynthesis.ICE

variable {D : Type*}

open Classical in
/-- The hypotheses in the finite class which pass the entire target. -/
noncomputable def correctHypotheses (hyps : Finset (Set D)) (correct : Set D → Prop) :
    Finset (Set D) :=
  hyps.filter correct

open Classical in
/-- The hypotheses in the finite class consistent with the current sample. -/
noncomputable def versionSpace (hyps : Finset (Set D))
    (consistent : Set D → Set D → Set (D × D) → Set D → Prop)
    (S : Set D × Set D × Set (D × D)) : Finset (Set D) :=
  hyps.filter (consistent S.1 S.2.1 S.2.2)

@[simp] theorem mem_correctHypotheses {hyps : Finset (Set D)} {correct : Set D → Prop} {H : Set D} :
    H ∈ correctHypotheses hyps correct ↔ H ∈ hyps ∧ correct H := by
  simp only [correctHypotheses, Finset.mem_filter]

@[simp] theorem mem_versionSpace {hyps : Finset (Set D)}
    {consistent : Set D → Set D → Set (D × D) → Set D → Prop}
    {S : Set D × Set D × Set (D × D)} {H : Set D} :
    H ∈ versionSpace hyps consistent S ↔ H ∈ hyps ∧ consistent S.1 S.2.1 S.2.2 H := by
  simp only [versionSpace, Finset.mem_filter]

/-- A trace of legal rejections. Each step chooses any consistent proposal from the class and
any legal rejecting reply; the reply is accumulated in the sample. The list of rejected
proposals is stored most recent first. An accepted proposal is not part of this trace. -/
inductive RejectionTrace (hyps : Finset (Set D)) (P N : Set D) (R : Set (D × D))
    (consistent : Set D → Set D → Set (D × D) → Set D → Prop)
    (start : Set D × Set D × Set (D × D)) :
    List (Set D) → (Set D × Set D × Set (D × D)) → Prop where
  | nil : RejectionTrace hyps P N R consistent start [] start
  | step {rejected : List (Set D)} {S : Set D × Set D × Set (D × D)}
      {H : Set D} {o : Observation D} :
      RejectionTrace hyps P N R consistent start rejected S →
      H ∈ hyps → consistent S.1 S.2.1 S.2.2 H → o.Rejects P N R H →
      RejectionTrace hyps P N R consistent start (H :: rejected) (o.add S.1 S.2.1 S.2.2)

section Interface

variable {hyps : Finset (Set D)} {P N : Set D} {R : Set (D × D)}
variable {correct : Set D → Prop}
variable {isSample : Set D → Set D → Set (D × D) → Prop}
variable {consistent : Set D → Set D → Set (D × D) → Set D → Prop}
variable (hcorrect : ∀ H : Set D, correct H ↔ H ∈ (↑hyps : Set (Set D)) ∧
  P ⊆ H ∧ N ∩ H = ∅ ∧ ∀ x y : D, (x, y) ∈ R → x ∈ H → y ∈ H)
variable (hsample : ∀ (E C : Set D) (I : Set (D × D)), isSample E C I ↔
  E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ P ∧ C ⊆ N ∧ I ⊆ R)
variable (hconsistent : ∀ (E C : Set D) (I : Set (D × D)) (H : Set D), consistent E C I H ↔
  isSample E C I ∧ H ∈ (↑hyps : Set (Set D)) ∧ E ⊆ H ∧ C ∩ H = ∅ ∧
    ∀ x y : D, (x, y) ∈ I → x ∈ H → y ∈ H)

include hsample hconsistent in
/-- On the empty sample every hypothesis of the class is available. -/
theorem versionSpace_empty : versionSpace hyps consistent (∅, ∅, ∅) = hyps := by
  ext H
  rw [mem_versionSpace]
  change H ∈ hyps ∧ consistent ∅ ∅ ∅ H ↔ H ∈ hyps
  rw [consistent_empty_iff hsample hconsistent]
  exact ⟨And.left, fun h => ⟨h, h⟩⟩

include hcorrect hsample hconsistent in
/-- The correct hypotheses remain available on every valid sample. -/
theorem correctHypotheses_subset_versionSpace {S : Set D × Set D × Set (D × D)}
    (hvalid : isSample S.1 S.2.1 S.2.2) :
    correctHypotheses hyps correct ⊆ versionSpace hyps consistent S := by
  intro H hm
  obtain ⟨hH, hgood⟩ := mem_correctHypotheses.mp hm
  exact mem_versionSpace.mpr ⟨hH, correct_consistent hcorrect hsample hconsistent hvalid hgood⟩

open Classical in
include hcorrect hsample hconsistent in
/-- A legal rejecting reply leaves a valid sample, containing every correct hypothesis in its
version space and excluding the rejected proposal and all previously eliminated hypotheses. -/
theorem versionSpace_after_rejection {S : Set D × Set D × Set (D × D)}
    {H : Set D} {o : Observation D} (hvalid : isSample S.1 S.2.1 S.2.2)
    (hbad : o.Rejects P N R H) :
    let T := o.add S.1 S.2.1 S.2.2
    isSample T.1 T.2.1 T.2.2 ∧
      correctHypotheses hyps correct ⊆ versionSpace hyps consistent T ∧
      versionSpace hyps consistent T ⊆ (versionSpace hyps consistent S).erase H := by
  obtain ⟨hv, hreject, hkeep, -⟩ := rejects_update hcorrect hsample hconsistent hvalid hbad
  refine ⟨hv, ?_, ?_⟩
  · intro K hK
    obtain ⟨hK, hgood⟩ := mem_correctHypotheses.mp hK
    exact mem_versionSpace.mpr ⟨hK, hkeep K hgood⟩
  · intro K hK
    obtain ⟨hK, hc⟩ := mem_versionSpace.mp hK
    refine Finset.mem_erase.mpr ⟨fun h => hreject (h ▸ hc), mem_versionSpace.mpr ⟨hK, ?_⟩⟩
    exact ((consistent_add_iff hsample hconsistent hvalid hbad.1).mp hc).1

open Classical in
include hcorrect hsample hconsistent in
private theorem trace_accounting {start S : Set D × Set D × Set (D × D)}
    {rejected : List (Set D)} (hstart : isSample start.1 start.2.1 start.2.2)
    (htrace : RejectionTrace hyps P N R consistent start rejected S) :
    let good := correctHypotheses hyps correct
    let W := versionSpace hyps consistent S
    isSample S.1 S.2.1 S.2.2 ∧ rejected.Nodup ∧ (∀ H ∈ rejected, H ∉ W) ∧
      rejected.length + (W \ good).card ≤ (versionSpace hyps consistent start \ good).card := by
  let good := correctHypotheses hyps correct
  induction htrace with
  | nil => exact ⟨hstart, List.nodup_nil, by simp, by simp⟩
  | @step rejected S H o htrace hH hcons hbad ih =>
    obtain ⟨hv, hnodup, hexcluded, hbudget⟩ := ih
    obtain ⟨hnext, -, hsub⟩ := versionSpace_after_rejection hcorrect hsample hconsistent hv hbad
    let W := versionSpace hyps consistent S
    let W' := versionSpace hyps consistent (o.add S.1 S.2.1 S.2.2)
    have hnow : H ∈ W := mem_versionSpace.mpr ⟨hH, hcons⟩
    have hgone : H ∉ W' := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
    have hwrong : H ∈ W \ good := Finset.mem_sdiff.mpr
      ⟨hnow, fun hm => ((rejects_iff_not_correct hcorrect hH).mp ⟨o, hbad⟩)
        (mem_correctHypotheses.mp hm).2⟩
    have hdecrease : (W' \ good).card < (W \ good).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro K hm
        obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hm
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (hsub hm)).2, hn⟩
      · intro heq
        rw [← heq] at hwrong
        exact hgone (Finset.mem_sdiff.mp hwrong).1
    refine ⟨hnext, List.nodup_cons.mpr ⟨fun hm => hexcluded H hm hnow, hnodup⟩, ?_, ?_⟩
    · intro K hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hgone
      · exact fun hm => hexcluded K hk (Finset.mem_erase.mp (hsub hm)).2
    · change rejected.length + 1 + (W' \ good).card ≤ _
      change rejected.length + (W \ good).card ≤ _ at hbudget
      omega

open Classical in
include hcorrect hsample hconsistent in
/-- **Finite-class convergence of a consistent ICE learner.** Start from the empty sample in a
finite class `hyps`, with at least one correct hypothesis. For every legal prefix, all correct
hypotheses remain available, the rejected proposals are distinct and cannot return, and the
number of rejections plus the number of remaining incorrect hypotheses is bounded by
`|hyps| - |correct hypotheses|`. Any next consistent proposal is either correct (and counts as
one more proposal) or has a legal reply extending the prefix. At the rejection bound every
remaining choice is correct. This is a bound on every sequence of legal choices, not a cost
bound for the checks. -/
theorem finite_convergence {S : Set D × Set D × Set (D × D)} {rejected : List (Set D)}
    (hrealizable : (correctHypotheses hyps correct).Nonempty)
    (htrace : RejectionTrace hyps P N R consistent (∅, ∅, ∅) rejected S) :
    let good := correctHypotheses hyps correct
    let W := versionSpace hyps consistent S
    let bound := hyps.card - good.card
    good ⊆ W ∧ W.Nonempty ∧ rejected.Nodup ∧ (∀ H ∈ rejected, H ∉ W) ∧
      rejected.length + (W \ good).card ≤ bound ∧ rejected.length ≤ bound ∧
      (∀ H ∈ W, (correct H ∧ rejected.length + 1 ≤ bound + 1) ∨
        ∃ o : Observation D, o.Rejects P N R H ∧
          RejectionTrace hyps P N R consistent (∅, ∅, ∅) (H :: rejected) (o.add S.1 S.2.1 S.2.2)) ∧
      (bound ≤ rejected.length → ∀ H ∈ W, correct H) := by
  let good := correctHypotheses hyps correct
  let W := versionSpace hyps consistent S
  obtain ⟨hv, hnodup, hgone, hbudget⟩ :=
    trace_accounting hcorrect hsample hconsistent (isSample_empty hsample) htrace
  have hgood : good ⊆ hyps := fun _ hm => (mem_correctHypotheses.mp hm).1
  rw [versionSpace_empty hsample hconsistent, Finset.card_sdiff_of_subset hgood] at hbudget
  have hle : rejected.length ≤ hyps.card - good.card :=
    (Nat.le_add_right ..).trans hbudget
  have hsub : good ⊆ W := correctHypotheses_subset_versionSpace hcorrect hsample hconsistent hv
  obtain ⟨K, hK⟩ := hrealizable
  refine ⟨hsub, ⟨K, hsub hK⟩, hnodup, hgone, hbudget, hle, ?_, ?_⟩
  · intro H hm
    obtain ⟨hH, hc⟩ := mem_versionSpace.mp hm
    by_cases hg : correct H
    · exact Or.inl ⟨hg, Nat.succ_le_succ hle⟩
    · obtain ⟨o, ho⟩ := (rejects_iff_not_correct hcorrect hH).mpr hg
      exact Or.inr ⟨o, ho, htrace.step hH hc ho⟩
  · intro hb H hm
    by_contra hn
    have hin : H ∈ W \ good :=
      Finset.mem_sdiff.mpr ⟨hm, fun h => hn (mem_correctHypotheses.mp h).2⟩
    have hpos : 0 < (W \ good).card := Finset.card_pos.mpr ⟨H, hin⟩
    change rejected.length + (W \ good).card ≤ hyps.card - good.card at hbudget
    change hyps.card - good.card ≤ rejected.length at hb
    omega

include hcorrect hsample hconsistent in
/-- In a realizable finite class there is no unbounded sequence of legal rejection prefixes
from the empty sample. A valid choice is always available by `finite_convergence`. -/
theorem no_unbounded_rejection_traces (hrealizable : (correctHypotheses hyps correct).Nonempty) :
    ¬ ∀ n : ℕ, ∃ (rejected : List (Set D)) (S : Set D × Set D × Set (D × D)),
      rejected.length = n ∧ RejectionTrace hyps P N R consistent (∅, ∅, ∅) rejected S := by
  intro hall
  obtain ⟨rejected, S, hlen, htrace⟩ := hall (hyps.card - (correctHypotheses hyps correct).card + 1)
  obtain ⟨-, -, -, -, -, hle, -, -⟩ :=
    finite_convergence hcorrect hsample hconsistent hrealizable htrace
  rw [hlen] at hle
  exact Nat.not_succ_le_self _ hle

end Interface

end Cslib.ProgramSynthesis.ICE
