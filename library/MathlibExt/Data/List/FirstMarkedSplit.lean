/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic

/-!
# Cutting a word at its first still-required symbol

Mark some distinct symbols, not occurrences. If all marked symbols occur in a word,
the prefix before its first marked occurrence contains none, and the suffix contains
every *other* marked symbol. No assumption of distinct letters in the word is needed.
-/

public section
namespace List

-- The cut symbol can occur repeatedly later in the word.
/-- **First-mark decomposition with a residual coverage certificate.** If `S` is nonempty and every
element of `S` occurs in `l`, then `l = p ++ i :: q` for some `i ∈ S` such that no element of `p`
lies in `S` and every element of `S` other than `i` occurs in `q`.

Source: finite word decomposition proved here. -/
theorem exists_first_mark_split {α : Type*} [DecidableEq α] (l : List α) {S : Finset α}
    (ne : S.Nonempty) (covers : ∀ i ∈ S, i ∈ l) : ∃ i ∈ S, ∃ p q,
      l = p ++ i :: q ∧ (∀ j ∈ p, j ∉ S) ∧ ∀ j ∈ S.erase i, j ∈ q := by
  induction l with
  | nil => obtain ⟨i,m⟩ := ne; cases covers i m
  | cons a l ih =>
    by_cases first : a ∈ S
    · refine ⟨a,first,[],l,rfl,by simp,?_⟩; intro j mj
      obtain ⟨neq,mem⟩ := Finset.mem_erase.mp mj
      exact (mem_cons.mp (covers j mem)).resolve_left neq
    · have rest (i) (m : i ∈ S) : i ∈ l := (mem_cons.mp (covers i m)).resolve_left
          (fun eq => first (eq ▸ m))
      obtain ⟨i,m,p,q,rfl,clean,full⟩ := ih rest
      exact ⟨i,m,a::p,q,rfl,by intro j h; rcases mem_cons.mp h with rfl|h <;> simp_all,full⟩

end List
