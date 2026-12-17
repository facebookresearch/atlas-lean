/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sublist sums as sums over sets of positions

The sums of the sublists of a list are the sums of its entries over sets of positions.

## Main results

* `List.exists_sublist_map_sum_eq_iff`: for a duplicate-free list `L` of indices and a function
  `f`, a value is the sum of a sublist of `L.map f` exactly when it is the sum of `f` over a set of
  entries of `L`.
* `List.map_get_filter_ne_finRange`: listing the entries at all positions other than `i`, in order,
  gives `l.eraseIdx i`.
* `List.exists_sublist_eraseIdx_sum_eq_iff`: a value is the sum of a sublist of `l.eraseIdx i`
  exactly when it is the sum of the entries of `l` over a set of positions not containing `i`.
* `List.sum_getElem_le_sum`: in a canonically ordered monoid, the entries at any set of positions
  sum to at most the sum of the list.
-/

@[expose] public section

namespace List

open Finset

/-- **Sublist sums of a mapped duplicate-free list.** For a duplicate-free list `L` of indices and
`f : ι → M`, a value `z` is the sum of a sublist of `L.map f` if and only if `z = ∑ j ∈ S, f j`
for some finite set `S` of entries of `L`. -/
theorem exists_sublist_map_sum_eq_iff {ι M : Type*} [AddCommMonoid M] (L : List ι) (hL : L.Nodup)
    (f : ι → M) (z : M) :
    (∃ ys : List M, ys.Sublist (L.map f) ∧ ys.sum = z) ↔
      ∃ S : Finset ι, (∀ j ∈ S, j ∈ L) ∧ ∑ j ∈ S, f j = z := by
  classical
  constructor
  · rintro ⟨ys, hys, rfl⟩
    obtain ⟨l', hl', rfl⟩ := sublist_map_iff.1 hys
    exact ⟨l'.toFinset, fun j hj => hl'.subset (mem_toFinset.1 hj), sum_toFinset f (hL.sublist hl')⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(L.filter (· ∈ S)).map f, filter_sublist.map f, ?_⟩
    have hto : (L.filter (· ∈ S)).toFinset = S := by
      ext j
      simp only [mem_toFinset, mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hS j h, h⟩⟩
    rw [← sum_toFinset f (hL.filter _), hto]

/-- **The entries at the other positions.** Listing, in order, the entries of `l` at all positions
other than `i` gives `l.eraseIdx i`. -/
theorem map_get_filter_ne_finRange {α : Type*} (l : List α) (i : Fin l.length) :
    ((finRange l.length).filter (· ≠ i)).map l.get = l.eraseIdx i := by
  induction l with
  | nil => exact i.elim0
  | cons a l ih =>
    have hmap : ((a :: l).get ∘ Fin.succ) = l.get := by
      funext k
      simp
    have hget : (finRange l.length).map l.get = l := by
      rw [← ofFn_eq_map, ofFn_get]
    refine Fin.cases ?_ (fun i' => ?_) i
    · change ((finRange (l.length + 1)).filter (· ≠ 0)).map (a :: l).get = _
      rw [finRange_succ, filter_cons_of_neg (by simp), filter_eq_self.2 (by simp), map_map, hmap,
        hget]
      rfl
    · change ((finRange (l.length + 1)).filter (· ≠ i'.succ)).map (a :: l).get = _
      rw [finRange_succ, filter_cons_of_pos (by simp [(Fin.succ_ne_zero i').symm]), filter_map,
        map_cons, map_map]
      have hp : ((fun j => decide (j ≠ i'.succ)) ∘ Fin.succ) = fun j => decide (j ≠ i') := by
        funext j
        simp
      rw [hp, hmap]
      have := ih i'
      simp only [get_eq_getElem, Fin.val_zero, getElem_cons_zero, Fin.val_succ,
        eraseIdx_cons_succ, this]

/-- **Sublist sums after erasing a position.** A value `z` is the sum of a sublist of
`l.eraseIdx i` if and only if `z = ∑ j ∈ S, l[j]` for some set `S` of positions of `l` with
`i ∉ S`. -/
theorem exists_sublist_eraseIdx_sum_eq_iff {M : Type*} [AddCommMonoid M] (l : List M)
    (i : Fin l.length) (z : M) :
    (∃ ys : List M, ys.Sublist (l.eraseIdx i) ∧ ys.sum = z) ↔
      ∃ S : Finset (Fin l.length), i ∉ S ∧ ∑ j ∈ S, l[j] = z := by
  rw [← map_get_filter_ne_finRange,
    exists_sublist_map_sum_eq_iff _ ((nodup_finRange _).filter _)]
  refine exists_congr fun S => ?_
  simp only [mem_filter, mem_finRange, true_and, decide_eq_true_eq, get_eq_getElem]
  exact and_congr_left fun _ => ⟨fun h hi => h i hi rfl, fun h j hj hji => h (hji ▸ hj)⟩

/-- **A set of positions sums to at most the whole list.** In a canonically ordered additive
monoid, `∑ j ∈ S, l[j] ≤ l.sum` for every set `S` of positions of `l`. -/
theorem sum_getElem_le_sum {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
    [IsOrderedAddMonoid M] (l : List M) (S : Finset (Fin l.length)) :
    ∑ j ∈ S, l[j] ≤ l.sum := by
  rw [← Fin.sum_univ_getElem]
  exact sum_le_sum_of_subset (subset_univ S)

end List
