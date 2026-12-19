/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPattern

/-! # Closest Assignment -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function

variable {α β : Type*}

-- A partial labeling uses one distinct dummy for each unfilled slot.
def label (p : β → Option α) (i : β) : α ⊕ β :=
  (p i).elim (Sum.inr i) Sum.inl

def Compatible (p : β → Option α) (r : β ↪ α) : Prop :=
  ∀ i a, p i = some a → r i = a

def labelEmbedding (p : β → Option α) (r : β ↪ α) (h : Compatible p r) : β ↪ (α ⊕ β) :=
  ⟨label p, by
    intro i j he
    cases hi : p i with
    | none =>
      cases hj : p j with
      | none => exact Sum.inr.inj (by simpa only [label, hi, hj, Option.elim_none] using he)
      | some y => simp [label, hi, hj] at he
    | some x =>
      cases hj : p j with
      | none => simp [label, hi, hj] at he
      | some y =>
        have hxy : x = y := Sum.inl.inj (by simpa only [label, hi, hj, Option.elim_some] using he)
        exact r.injective ((h i x hi).trans (hxy.trans (h j y hj).symm))⟩

lemma fresh_label {p : β → Option α} {r : β ↪ α} (h : Compatible p r) {i : β}
    (hi : p i = none) : Sum.inl (r i) ∉ Set.range (labelEmbedding p r h) := by
  rintro ⟨j,hj⟩
  change label p j = Sum.inl (r i) at hj
  cases h' : p j with
  | none => simp [label,h'] at hj
  | some x =>
    have hx : x = r i := Sum.inl.inj (by simpa only [label,h',Option.elim_some] using hj)
    have he : j = i := r.injective ((h j x h').trans hx)
    subst j
    rw [hi] at h'
    cases h'

variable [DecidableEq β]

abbrev fill (p : β → Option α) (r : β ↪ α) (i : β) : β → Option α :=
  update p i (some (r i))

lemma compatible_fill {p : β → Option α} {r : β ↪ α} (h : Compatible p r) (i : β) :
    Compatible (fill p r i) r := by
  intro j a hj
  by_cases he : j = i
  · subst j
    exact Option.some.inj (by simpa only [fill, update_self] using hj)
  · exact h j a (by simpa only [fill, update_of_ne he] using hj)

variable [DecidableEq α]

lemma labelEmbedding_fill {p : β → Option α} {r : β ↪ α} (h : Compatible p r) {i : β}
    (hi : p i = none) :
    labelEmbedding (fill p r i) r (compatible_fill h i) =
      swapImage (labelEmbedding p r h) i (Sum.inl (r i)) := by
  ext j
  by_cases he : j = i
  · subst j
    rw [show swapImage (labelEmbedding p r h) i (Sum.inl (r i)) i = Sum.inl (r i) from
      Equiv.swap_apply_left _ _]
    change label (fill p r i) i = _
    simp only [label, fill, update_self, Option.elim_some]
  · rw [show swapImage (labelEmbedding p r h) i (Sum.inl (r i)) j = labelEmbedding p r h j from
      Equiv.swap_apply_of_ne_of_ne (fun h' => he ((labelEmbedding p r h).injective h'))
        (fun h' => fresh_label h hi ⟨j, h'⟩)]
    change label (fill p r i) j = label p j
    simp only [label,fill,update_of_ne he]

variable [Fintype α] [Fintype β]

noncomputable abbrev assignmentCost (a : Perm β) (B : Perm (α ⊕ β))
    (p : β → Option α) (r : β ↪ α) (h : Compatible p r) : ℕ :=
  moveCount ((a.viaEmbedding (labelEmbedding p r h))⁻¹ * B)

omit [DecidableEq α] in
lemma cost_fill_le (a : Perm β) (B : Perm (α ⊕ β)) {p : β → Option α} {r : β ↪ α}
    (h : Compatible p r) {i : β} (hi : p i = none) (hfix : B (Sum.inr i) = Sum.inr i) :
    assignmentCost a B (fill p r i) r (compatible_fill h i) ≤ assignmentCost a B p r h := by
  classical
  unfold assignmentCost
  rw [labelEmbedding_fill h hi]
  have ht : labelEmbedding p r h i = Sum.inr i := by
    change label p i = Sum.inr i
    simp only [label,hi,Option.elim_none]
  exact pattern_distance_replace _ _ _ _ _ (fresh_label h hi) (by simpa only [ht] using hfix)

omit [DecidableEq α] in
lemma cost_fill_eq (a : Perm β) (B : Perm (α ⊕ β)) {p : β → Option α} {r : β ↪ α}
    (h : Compatible p r) {i : β} (hi : p i = none) (hfix : B (Sum.inr i) = Sum.inr i)
    (hr : B (Sum.inl (r i)) = Sum.inl (r i)) :
    assignmentCost a B (fill p r i) r (compatible_fill h i) = assignmentCost a B p r h := by
  classical
  unfold assignmentCost
  rw [labelEmbedding_fill h hi]
  have ht : labelEmbedding p r h i = Sum.inr i := by
    change label p i = Sum.inr i
    simp only [label,hi,Option.elim_none]
  exact pattern_distance_replace_eq _ _ _ _ _ (fresh_label h hi) (by simpa only [ht] using hfix) hr

abbrev full (r : β ↪ α) : β → Option α := fun i => some (r i)

omit [DecidableEq β] [DecidableEq α] [Fintype α] [Fintype β] in
lemma compatible_full (r : β ↪ α) : Compatible (full r) r := fun _ _ h => Option.some.inj h

-- A completion never increases the distance. It preserves the distance if
-- every newly chosen real label is fixed by this target permutation.
omit [DecidableEq β] [DecidableEq α] in
lemma cost_completion (a : Perm β) (B : Perm (α ⊕ β)) (r : β ↪ α)
    (p : β → Option α) (h : Compatible p r) (hD : ∀ i, B (Sum.inr i) = Sum.inr i) :
    assignmentCost a B (full r) r (compatible_full r) ≤ assignmentCost a B p r h ∧
      ((∀ i, p i = none → B (Sum.inl (r i)) = Sum.inl (r i)) →
        assignmentCost a B (full r) r (compatible_full r) = assignmentCost a B p r h) := by
  classical
  have aux (left : List β) (p : β → Option α) (h : Compatible p r)
      (hc : ∀ i, p i = none → i ∈ left) :
      assignmentCost a B (full r) r (compatible_full r) ≤ assignmentCost a B p r h ∧
        ((∀ i, p i = none → B (Sum.inl (r i)) = Sum.inl (r i)) →
         assignmentCost a B (full r) r (compatible_full r) = assignmentCost a B p r h) := by
    induction left generalizing p with
    | nil =>
      have he : p = full r := by
        funext i
        cases hpi : p i with
        | none => exact False.elim (List.not_mem_nil (hc i hpi))
        | some z => exact congrArg some (h i z hpi).symm
      subst p
      exact ⟨le_rfl,fun _ => rfl⟩
    | cons i left ih =>
      cases hi : p i with
      | some z =>
        apply ih p h
        intro j hj
        rcases List.mem_cons.mp (hc j hj) with he | he
        · subst j; rw [hi] at hj; cases hj
        · exact he
      | none =>
        let q := fill p r i
        have hq := compatible_fill h i
        have hnot (j) (hj : q j = none) : j ≠ i := by
          intro he
          subst j
          simp [q,fill] at hj
        have hleft (j) (hj : q j = none) : p j = none := by
          simpa only [q, fill, update_of_ne (hnot j hj)] using hj
        have hcovered (j) (hj : q j = none) : j ∈ left :=
          (List.mem_cons.mp (hc j (hleft j hj))).resolve_left (hnot j hj)
        obtain ⟨hle,heq⟩ := ih q hq hcovered
        exact ⟨hle.trans (cost_fill_le a B h hi (hD i)),fun hh =>
          (heq (fun j hj => hh j (hleft j hj))).trans (cost_fill_eq a B h hi (hD i) (hh i hi))⟩
  exact aux Finset.univ.toList p h (fun i _ => by simp)

omit [DecidableEq β] [DecidableEq α] in
lemma failing_target_forces_branch (a : Perm β) (B : Perm (α ⊕ β)) (r : β ↪ α)
    (p : β → Option α) (h : Compatible p r) (hD : ∀ i, B (Sum.inr i) = Sum.inr i)
    (rad : ℕ) (hfail : rad < assignmentCost a B p r h)
    (hok : assignmentCost a B (full r) r (compatible_full r) ≤ rad) :
    ∃ i, p i = none ∧ B (Sum.inl (r i)) ≠ Sum.inl (r i) := by
  classical
  by_contra hbad
  have he := (cost_completion a B r p h hD).2 (fun i hi => by
    by_contra hne
    exact hbad ⟨i,hi,hne⟩)
  rw [he] at hok
  exact (Nat.not_le_of_gt hfail) hok

end Cslib.Complexity.PermutationConsensus.ClosestSearch
