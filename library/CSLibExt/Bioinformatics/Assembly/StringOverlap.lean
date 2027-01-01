/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# String overlap and merge

Overlap formulation of the shortest common superstring problem: the overlap of
two strings is the longest suffix of the first that is also a prefix of the
second, and merging splices the second string onto the first along that
overlap. Folding `merge` over a fixed ordering yields a common superstring of
the inputs (soundness along that ordering; no optimality claim).

Reference: Dan Gusfield, Algorithms on Strings, Trees and Sequences: Computer
Science and Computational Biology, Cambridge University Press, 1997, Ch. 1.
-/

namespace Cslib.Bioinformatics.Assembly.StringOverlap

/-- `OverlapMatch a b k`: `k ≤ min |a| |b|` and the length-`k` suffix of `a` equals the length-`k`
prefix of `b`. -/
def OverlapMatch {α : Type*} [DecidableEq α] (a b : List α) (k : Nat) : Prop :=
  k ≤ a.length ∧ k ≤ b.length ∧ a.drop (a.length - k) = b.take k

/-- The greatest `k ≤ n` with `OverlapMatch a b k`, searching from `n` down; `0` if none is
positive. -/
def overlapAux {α : Type*} [DecidableEq α] (a b : List α) : Nat → Nat
  | 0 => 0
  | (n + 1) =>
    if (n + 1) ≤ min a.length b.length ∧
        a.drop (a.length - (n + 1)) = b.take (n + 1) then (n + 1)
    else overlapAux a b n

/-- Largest overlap length between `a` and `b`. -/
def overlap {α : Type*} [DecidableEq α] (a b : List α) : Nat :=
  overlapAux a b (min a.length b.length)

theorem overlapAux_le {α : Type*} [DecidableEq α] (a b : List α) (n : Nat) :
    overlapAux a b n ≤ n := by
  induction n with
  | zero => simp [overlapAux]
  | succ n ih =>
    unfold overlapAux
    split_ifs with h <;> omega

theorem overlapAux_le_min {α : Type*} [DecidableEq α] (a b : List α) (n : Nat) :
    overlapAux a b n ≤ min a.length b.length := by
  induction n with
  | zero => simp [overlapAux]
  | succ n ih =>
    unfold overlapAux
    split_ifs with h
    · exact h.1
    · exact ih

theorem overlapAux_match {α : Type*} [DecidableEq α] (a b : List α) (n : Nat) :
    n ≤ min a.length b.length → OverlapMatch a b (overlapAux a b n) := by
  induction n with
  | zero => exact fun _ => ⟨Nat.zero_le _, Nat.zero_le _, by simp [overlapAux]⟩
  | succ n ih =>
    intro hn
    unfold overlapAux
    split_ifs with h
    · exact ⟨(Nat.le_min.mp hn).1, (Nat.le_min.mp hn).2, h.2⟩
    · exact ih (by omega)

theorem overlapAux_ge {α : Type*} [DecidableEq α] (a b : List α) (n : Nat) :
    ∀ (k : Nat), OverlapMatch a b k → k ≤ n → n ≤ min a.length b.length →
      k ≤ overlapAux a b n := by
  induction n with
  | zero => exact fun _ _ hkn _ => hkn
  | succ n ih =>
    intro k hk hkn hn
    unfold overlapAux
    split_ifs with h
    · exact hkn
    · obtain rfl | hlt := Nat.eq_or_lt_of_le hkn
      · exact absurd ⟨hn, hk.2.2⟩ h
      · exact ih k hk (by omega) (by omega)

theorem overlap_match {α : Type*} [DecidableEq α] (a b : List α) :
    OverlapMatch a b (overlap a b) :=
  overlapAux_match a b (min a.length b.length) (Nat.le_refl _)

theorem overlap_le_left {α : Type*} [DecidableEq α] (a b : List α) :
    overlap a b ≤ a.length :=
  (overlap_match a b).1

theorem overlap_le_right {α : Type*} [DecidableEq α] (a b : List α) :
    overlap a b ≤ b.length :=
  (overlap_match a b).2.1

theorem overlap_ge_of_match {α : Type*} [DecidableEq α] (a b : List α) (k : Nat)
    (hk : OverlapMatch a b k) : k ≤ overlap a b :=
  overlapAux_ge a b (min a.length b.length) k hk
    (Nat.le_min.mpr ⟨hk.1, hk.2.1⟩) (Nat.le_refl _)

/-- Characterization: `overlap` is the greatest matching length. -/
theorem overlap_spec {α : Type*} [DecidableEq α] (a b : List α) (k : Nat) :
    k = overlap a b ↔
      OverlapMatch a b k ∧ ∀ k' : Nat, OverlapMatch a b k' → k' ≤ k :=
  ⟨fun h => h ▸ ⟨overlap_match a b, overlap_ge_of_match a b⟩, fun h =>
    Nat.le_antisymm (overlap_ge_of_match a b k h.1) (h.2 _ (overlap_match a b))⟩

/-- Splice `b` onto `a` along their overlap. -/
def merge {α : Type*} [DecidableEq α] (a b : List α) : List α :=
  a ++ b.drop (overlap a b)

theorem length_merge {α : Type*} [DecidableEq α] (a b : List α) :
    (merge a b).length = a.length + b.length - overlap a b := by
  have hle : overlap a b ≤ b.length := overlap_le_right a b
  simp only [merge, List.length_append, List.length_drop]
  omega

theorem isSuffix_merge {α : Type*} [DecidableEq α] (a b : List α) :
    b <:+ merge a b := by
  have h := List.drop_suffix (a.length - overlap a b) a
  rw [(overlap_match a b).2.2, ← List.suffix_append_self_iff (l₃ := b.drop (overlap a b)),
    List.take_append_drop] at h
  exact h

/-- Left fold of `merge` over a fixed ordering. -/
def mergeAll {α : Type*} [DecidableEq α] (l : List (List α)) : List α :=
  l.foldl merge []

theorem foldl_merge_prefix {α : Type*} [DecidableEq α] (l : List (List α)) :
    ∀ (init : List α), init <+: l.foldl merge init := by
  induction l with
  | nil => exact fun _ => List.prefix_rfl
  | cons hd tl ih => exact fun init => (List.prefix_append init _).trans (ih _)

theorem foldl_merge_contains {α : Type*} [DecidableEq α] (l : List (List α)) :
    ∀ (init s : List α), s ∈ l → s <:+: (l.foldl merge init) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    intro init s hmem
    obtain rfl | hmem := List.mem_cons.mp hmem
    · exact (isSuffix_merge init s).isInfix.trans (foldl_merge_prefix tl _).isInfix
    · exact ih _ _ hmem

/-- Every string of the list `l` is a contiguous substring of `mergeAll l` (superstring
soundness). -/
theorem mem_mergeAll_contains {α : Type*} [DecidableEq α] (l : List (List α))
    (s : List α) (hmem : s ∈ l) : s <:+: mergeAll l :=
  foldl_merge_contains l [] s hmem

/-- Regrouping coherence of the fold along a fixed ordering: merging along
`l₁ ++ l₂` equals folding `l₂` onto the merge of `l₁`. Binary `merge` itself
is not associative (see `merge_not_associative`); the well-defined object is
the fold along a fixed ordering. -/
theorem mergeAll_append {α : Type*} [DecidableEq α] (l₁ l₂ : List (List α)) :
    mergeAll (l₁ ++ l₂) = l₂.foldl merge (mergeAll l₁) := by
  simp [mergeAll, List.foldl_append]

/-- Length unfolds one step along the fold; `length_merge` gives the
single-step length from the current accumulator. -/
theorem length_foldl_merge_cons {α : Type*} [DecidableEq α] (init s : List α)
    (l : List (List α)) :
    ((s :: l).foldl merge init).length =
      (l.foldl merge (merge init s)).length := by
  simp only [List.foldl_cons]

/-- Length of `mergeAll` over a cons ordering, in fold form. -/
theorem length_mergeAll_cons {α : Type*} [DecidableEq α] (s : List α)
    (l : List (List α)) :
    (mergeAll (s :: l)).length = (l.foldl merge (merge [] s)).length := by
  simp [mergeAll, List.foldl_cons]

/-- One fold step tracking the merged length alongside the accumulator: each
step adds `s.length - overlap` with the current accumulator. -/
def mergeLenStep {α : Type*} [DecidableEq α] (p : List α × Nat) (s : List α) :
    List α × Nat :=
  (merge p.1 s, p.2 + s.length - overlap p.1 s)

/-- Starting from `(init, init.length)`, the tracked length equals the length of the fold of
`merge` from `init`. -/
theorem foldl_mergeLenStep_snd {α : Type*} [DecidableEq α] (l : List (List α)) :
    ∀ (init : List α),
      (l.foldl mergeLenStep (init, init.length)).2 =
        (l.foldl merge init).length := by
  induction l with
  | nil => exact fun _ => rfl
  | cons hd tl ih =>
    intro init
    simpa only [List.foldl_cons, mergeLenStep, length_merge] using ih (merge init hd)

/-- Length of `mergeAll` as a tracked fold from the empty accumulator. -/
theorem length_mergeAll_fold {α : Type*} [DecidableEq α] (l : List (List α)) :
    (mergeAll l).length = (l.foldl mergeLenStep ([], 0)).2 :=
  (foldl_mergeLenStep_snd l []).symm

/-- Binary `merge` is not associative: the two bracketings below evaluate to
`[1, 2]` and `[1, 2, 1, 2]` respectively. -/
theorem merge_not_associative :
    merge (merge [1] [2]) [1, 2] ≠ merge [1] (merge [2] [1, 2]) := by
  decide

/-- Full overlap holds exactly for suffixes. -/
theorem overlap_eq_right_length_iff_suffix {α : Type*} [DecidableEq α]
    (a b : List α) : overlap a b = b.length ↔ b <:+ a := by
  refine ⟨fun h => List.suffix_iff_eq_drop.mpr ?_, fun h => Nat.le_antisymm (overlap_le_right a b)
    (overlap_ge_of_match a b _ ⟨h.length_le, Nat.le_refl _, ?_⟩)⟩
  · simpa [h] using (overlap_match a b).2.2.symm
  · simpa using (List.suffix_iff_eq_drop.mp h).symm

/-- Substring-free inputs overlap strictly below full length, both ways. -/
theorem overlap_lt_of_substring_free {α : Type*} [DecidableEq α]
    (a b : List α) (hb : ¬b <:+: a) (ha : ¬a <:+: b) :
    overlap a b < b.length ∧ overlap b a < a.length :=
  ⟨Nat.lt_of_le_of_ne (overlap_le_right a b) fun h =>
      hb ((overlap_eq_right_length_iff_suffix a b).mp h).isInfix,
    Nat.lt_of_le_of_ne (overlap_le_right b a) fun h =>
      ha ((overlap_eq_right_length_iff_suffix b a).mp h).isInfix⟩

end Cslib.Bioinformatics.Assembly.StringOverlap
