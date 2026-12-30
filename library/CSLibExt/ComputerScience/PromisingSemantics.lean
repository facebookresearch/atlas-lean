/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm

/-!
# Relaxed reads with separators in PS 2.0

The messages belong to one location. Read order and the order of the input list may differ.
The message type keeps the identity of a message separate from its timestamp and its value.
-/

public section

namespace Cslib.PromisingSemantics

variable {M T A : Type*} [LinearOrder T]

/-- **Separator checks make relaxed reads select a subsequence.** Fix a finite list of messages
at one location. Each message has an upper timestamp endpoint in a linear order, distinct
across the list, and carries either a letter of an arbitrary alphabet (`some`) or a separator
(`none`). A finite sequence of reads selects only messages from this list. Starting at `view`,
each read selects an endpoint at least as large as the current view and sets the view to it.

Suppose a separator occurs between successive letter reads, equivalently every adjacent
pair of reads contains a separator. The letter reads select distinct messages in strictly
increasing endpoint order. The returned letters form a subsequence of the letters obtained
by sorting all messages by endpoint and dropping separators. Equal letters may occur at
different endpoints.

Source: Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and
Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", ESOP (2021),
doi:10.1007/978-3-030-72019-3_1; arXiv:2007.09944v5, Section 1, pp. 1:1–1:2 (relaxed read and
view update), and Section 3, proof of Theorem 3.1, pp. 1:11–1:12 (separator checks for indices
and letters) (not read; unverified). -/
theorem separated_reads_sublist (endpoint : M → T) (value : M → Option A)
    (messages reads : List M) (view : T)
    (distinct : (messages.map endpoint).Nodup) (used : reads ⊆ messages)
    (steps : (view :: reads.map endpoint).IsChain (· ≤ ·))
    (sep : reads.IsChain (fun x y => value x = none ∨ value y = none)) :
    (reads.filter fun x => (value x).isSome).Pairwise (fun x y => endpoint x < endpoint y) ∧
    (reads.filter fun x => (value x).isSome).Nodup ∧
    (reads.filterMap value).Sublist
      ((messages.mergeSort fun x y => decide (endpoint x ≤ endpoint y)).filterMap value) := by
  let letters := reads.filter fun x => (value x).isSome
  have strict : letters.Pairwise (fun x y => endpoint x < endpoint y) := by
    have sorted : reads.Pairwise (fun x y => endpoint x ≤ endpoint y) :=
      List.pairwise_map.mp (List.pairwise_cons.mp steps.pairwise).2
    have mono {i j : ℕ} (hi : i < reads.length) (hj : j < reads.length) (hij : i ≤ j) :
        endpoint reads[i] ≤ endpoint reads[j] := by
      rcases hij.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact sorted.rel_getElem_of_lt hi hj lt
    apply List.pairwise_filter.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hx _
    have hs : i + 1 < reads.length := lt_of_le_of_lt hij hj
    have letter : value reads[i] ≠ none := Option.ne_none_iff_isSome.mpr hx
    have next := (sep.getElem i hs).resolve_left letter
    refine lt_of_lt_of_le (lt_of_le_of_ne (mono hi hs (Nat.le_succ i)) ?_) (mono hs hj hij)
    intro he
    have eq := List.inj_on_of_nodup_map distinct (used (List.getElem_mem hi))
      (used (List.getElem_mem hs)) he
    exact letter (eq ▸ next)
  have unique : letters.Nodup :=
    strict.imp fun h eq => ne_of_lt h (congrArg endpoint eq)
  let ordered := messages.mergeSort fun x y => decide (endpoint x ≤ endpoint y)
  have perm : ordered.Perm messages := List.mergeSort_perm _ _
  have order : ordered.Pairwise (fun x y => endpoint x < endpoint y) := by
    apply List.pairwise_map.mp
    apply List.SortedLT.pairwise
    refine List.SortedLE.sortedLT_of_nodup ?_ ((perm.map endpoint).nodup_iff.mpr distinct)
    unfold ordered
    rw [List.map_mergeSort (s := fun a b => decide (a ≤ b)) (fun _ _ _ _ => rfl)]
    exact List.sortedLE_mergeSort
  have incl : letters ⊆ ordered :=
    fun _ h => perm.symm.subset (used (List.mem_filter.mp h).1)
  have : Std.Antisymm (fun x y => endpoint x < endpoint y) :=
    ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  have sub := List.sublist_of_subperm_of_pairwise (unique.subperm incl) strict order
  have project : letters.filterMap value = reads.filterMap value := by
    rw [List.filterMap_filter]
    congr 1
    funext x
    cases value x <;> rfl
  exact ⟨strict, unique, project ▸ sub.filterMap value⟩

end Cslib.PromisingSemantics
