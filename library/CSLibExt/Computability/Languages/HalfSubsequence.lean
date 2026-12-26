/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.InverseHom
import CSLibExt.Computability.Automata.VisiblyPushdown
import Mathlib.Basic.Finite.Sum

/-! # Subsequences retaining exactly half of a word -/

@[expose] public section

namespace Cslib.Language

open _root_.List Automata.VisiblyPushdown

variable {α : Type*}

/-- **Half-length subsequence image.** For a language $L$ over an alphabet $A$, retain a word
$w$ if some $y\in L$ has length $2|w|$ and deleting positions of $y$ gives $w$ in its original
order. The retained positions need not be consecutive.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 4,
Exercise 6(w), p. 19 of Lecture 4 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the operation. -/
def halfSubseq (L : Language α) : Language α :=
  {w | ∃ y ∈ L, w <+ y ∧ y.length = 2 * w.length}

private abbrev letter : α ⊕ α → α := Sum.elim id id

private abbrev keep (z : List (α ⊕ α)) : List α := (z.map eraseRight).flatten

private abbrev bits (z : List (α ⊕ α)) : List Bool := (z.map fun a => [a.isLeft]).flatten

private theorem exists_tagging {x y : List α} (h : x <+ y) :
    ∃ z : List (α ⊕ α), z.map letter = y ∧ keep z = x := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨z, rfl, rfl⟩ := ih
    exact ⟨Sum.inr a :: z, rfl, rfl⟩
  | cons_cons a _ ih =>
    obtain ⟨z, rfl, rfl⟩ := ih
    exact ⟨Sum.inl a :: z, rfl, rfl⟩

private theorem keep_sublist (z : List (α ⊕ α)) : keep z <+ z.map letter := by
  induction z with
  | nil => exact .slnil
  | cons a z ih =>
    cases a with
    | inl a => exact .cons_cons a ih
    | inr a => exact .cons a ih

private theorem balanced_iff (z : List (α ⊕ α)) :
    bits z ∈ equalLetterCounts ↔ z.length = 2 * (keep z).length := by
  have stats : (bits z).count true = (keep z).length ∧
      (bits z).count false + (keep z).length = z.length := by
    induction z with
    | nil => exact ⟨rfl, rfl⟩
    | cons s z ih =>
      rcases s with a | a <;> simp [bits, keep, eraseRight] at ih ⊢ <;> omega
  change (bits z).count false = (bits z).count true ↔ _
  omega

/-- **Context-free recognition of half-length subsequences.** Let $L$ be regular over a finite
alphabet. The words formed by retaining positions in increasing order from a word $y\in L$,
with exactly $2|w|$ letters in $y$ for the output $w$, form a context-free language.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 4,
Exercise 6(w), p. 19 of Lecture 4 (PDF p. 78),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The regularity question is posed for this operation on regular source languages. This theorem
proves the context-free upper bound for finite alphabets. The separate result
`paddedBlock_halfSubseq_regularity` supplies the counterexample to regularity. -/
theorem IsRegular.isContextFree_halfSubseq [Finite α] {L : Language α} (hL : L.IsRegular) :
    (halfSubseq L).IsContextFree := by
  let B : Language (α ⊕ α) := {z | bits z ∈ equalLetterCounts}
  let R : Language (α ⊕ α) := {z | z.map letter ∈ L}
  have hB : B.IsContextFree := IsContextFree.preimage_hom equalLetterCounts_isContextFree
    (fun a : α ⊕ α => [a.isLeft])
  let f : _root_.Language.Hom (α ⊕ α) α := ⟨List.map letter, rfl, fun _ _ => List.map_append⟩
  have hR : R.IsRegular := IsRegular.preimage f hL
  have heq : halfSubseq L = keep '' (B ⊓ R) := by
    ext w
    constructor
    · rintro ⟨y, hy, hs, hlen⟩
      obtain ⟨z, rfl, rfl⟩ := exists_tagging hs
      exact ⟨z, ⟨(balanced_iff z).2 (by simpa using hlen), hy⟩, rfl⟩
    · rintro ⟨z, ⟨hb, hr⟩, rfl⟩
      exact ⟨_, hr, keep_sublist z, by simpa using (balanced_iff z).1 hb⟩
  rw [heq]
  exact IsContextFree.homImage (IsContextFree.inf_isRegular hB hR) eraseRight

end Cslib.Language
