/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Cost
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Consecutive labels for chain jobs

The boolean mask is read by the existing `arcsFrom` encoder. A true bit at
position `i` emits exactly the arc from `i` to `i+1`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)

/-- Mask of a chain of length `n`, with no outgoing arc on its last job. -/
def mask (n : ℕ) := (List.range n).map fun k => decide (k + 1 < n)

/-- A mask has one bit per weight, and its arcs stay within the list. -/
def Valid (w : List ℕ) (bs : List Bool) :=
  bs.length = w.length ∧ ∀ i, bs[i]? = some true → i + 1 < w.length

/-- Slots increase along all true bits of the mask. -/
def Follows (bs : List Bool) (u : ℕ → ℕ) :=
  ∀ i, bs[i]? = some true → u i < u (i + 1)

/-- Sum a function of weight and slot over a list of consecutively labeled jobs. -/
def evaluate (w : List ℕ) (u : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range w.length, f (w.getD i 0) (u i)

variable {w : List ℕ} {bs : List Bool} {n : ℕ} {u : ℕ → ℕ}

/-- A true bit of a single chain is exactly a position with a successor. -/
theorem mask_true (n k : ℕ) : (mask n)[k]? = some true ↔ k + 1 < n := by
  by_cases h : k < n
  · simp [mask, h]
  · rw [List.getElem?_eq_none (by simp [mask]; omega)]
    simp
    omega

private theorem arc_spec (j : ℕ) (bs : List Bool) (e : ℕ × ℕ) :
    e ∈ arcsFrom j bs ↔ ∃ k, bs[k]? = some true ∧ e = (j + k, j + k + 1) := by
  induction bs generalizing j with
  | nil => simp [arcsFrom]
  | cons b bs ih =>
    rw [arcsFrom]
    constructor
    · split
      · rename_i hb
        rintro h
        rcases List.mem_cons.mp h with he | he
        · exact ⟨0, by simp [hb], by simpa using he⟩
        obtain ⟨k, hk, he⟩ := (ih (j + 1)).mp he
        exact ⟨k + 1, hk, by rw [he, show j + 1 + k = j + (k + 1) by omega]⟩
      · intro h
        obtain ⟨k, hk, he⟩ := (ih (j + 1)).mp h
        exact ⟨k + 1, hk, by rw [he, show j + 1 + k = j + (k + 1) by omega]⟩
    · rintro ⟨_ | k, hk, he⟩
      · simp at hk
        simp [hk, he]
      · have h : e ∈ arcsFrom (j + 1) bs :=
          (ih _).mpr ⟨k, hk, by rw [he, show j + 1 + k = j + (k + 1) by omega]⟩
        split <;> simp [h]

private theorem arc_nodup (j : ℕ) (bs : List Bool) : (arcsFrom j bs).Nodup := by
  induction bs generalizing j with
  | nil => simp [arcsFrom]
  | cons b bs ih =>
    rw [arcsFrom]
    split
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih _⟩
      rw [arc_spec]
      rintro ⟨k, _, h⟩
      simp at h
      omega
    · exact ih _

/-- Arcs of a valid mask are well-formed chains, including acyclicity. -/
theorem Valid.chains (h : Valid w bs) : ChainsWellFormed w.length (arcsFrom 0 bs) := by
  have he (e : ℕ × ℕ) (ha : e ∈ arcsFrom 0 bs) :
      e.2 = e.1 + 1 ∧ e.2 < w.length := by
    obtain ⟨k, hk, rfl⟩ := (arc_spec _ _ _).mp ha
    simpa using h.2 k hk
  refine ⟨arc_nodup _ _, ?_, ?_, ?_, ?_⟩
  · intro e ha
    have := he e ha
    omega
  · intro e ha f hb h'
    have := he e ha
    have := he f hb
    exact Prod.ext h' (by omega)
  · intro e ha f hb h'
    have := he e ha
    have := he f hb
    exact Prod.ext (by omega) h'
  · have hl (i j : ℕ) (hp : Relation.TransGen (fun i j => (i, j) ∈ arcsFrom 0 bs) i j) :
        i < j := by
      induction hp with
      | single ha =>
        have := (he _ ha).1
        dsimp at this
        omega
      | tail _ ha ih =>
        have := (he _ ha).1
        dsimp at this
        omega
    exact fun i h' => lt_irrefl i (hl i i h')

/-- Prepending the weights and mask of one chain preserves validity. -/
theorem Valid.prepend (h : Valid w bs) (n : ℕ) (v : ℕ → ℕ) :
    Valid ((List.range n).map v ++ w) (mask n ++ bs) := by
  have hl : (mask n).length = n := by simp [mask]
  constructor
  · simp [hl, h.1]
  · intro i hi
    simp only [List.length_append, List.length_map, List.length_range]
    by_cases he : i < (mask n).length
    · rw [List.getElem?_append_left he] at hi
      have := (mask_true _ _).mp hi
      omega
    · rw [List.getElem?_append_right (by omega)] at hi
      have := h.2 _ hi
      omega

/-- The mask separates the first chain from the remaining jobs with a label shift. -/
theorem follows_prepend (bs : List Bool) (n : ℕ) (u : ℕ → ℕ) :
    Follows (mask n ++ bs) u ↔ Steps n u ∧ Follows bs (fun i => u (n + i)) := by
  have hl : (mask n).length = n := by simp [mask]
  constructor
  · intro h
    constructor
    · intro k hk
      apply h
      rw [List.getElem?_append_left (by omega)]
      exact (mask_true n k).mpr hk
    · intro i hi
      apply h (n + i)
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      exact hi
  · rintro ⟨hs, ht⟩ i hi
    by_cases he : i < (mask n).length
    · rw [List.getElem?_append_left he] at hi
      exact hs i ((mask_true n i).mp hi)
    rw [List.getElem?_append_right (by omega), hl] at hi
    have hh := ht _ hi
    dsimp only at hh
    rwa [← add_assoc, Nat.add_sub_of_le (by omega)] at hh

/-- Split a sum over flat labels into one chain sum and the shifted remainder. -/
theorem evaluate_prepend (w : List ℕ) (n : ℕ) (v u : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    evaluate ((List.range n).map v ++ w) u f =
      (∑ k ∈ range n, f (v k) (u k)) + evaluate w (fun i => u (n + i)) f := by
  unfold evaluate
  rw [List.length_append, List.length_map, List.length_range, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map, List.getElem_range]
  · apply sum_congr rfl
    intro i _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right
      (show ((List.range n).map v).length ≤ n + i by simp), List.length_map,
      List.length_range, Nat.add_sub_cancel_left]

/-- Evaluation on a list equals the sum over its finite label type by
`Fin.sum_univ_eq_sum_range`, since each label indexes an entry of the list. -/
theorem evaluate_fin (w : List ℕ) (u : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    evaluate w u f = ∑ j, f (w.get j) (u j.val) := by
  unfold evaluate
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.isLt]; rfl

/-- For a valid mask, increasing along true bits is equivalent to respecting
the encoded precedence constraints on finite labels. -/
theorem Valid.follows_iff (h : Valid w bs) (u : ℕ → ℕ) :
    Follows bs u ↔ ∀ i j : Fin w.length, Prec (arcsFrom 0 bs) i j → u i.val < u j.val := by
  constructor
  · intro hf i j hij
    obtain ⟨k, hk, he⟩ := (arc_spec 0 bs _).mp hij
    simp only [Prod.mk.injEq, zero_add] at he
    rw [he.1, he.2]
    exact hf _ hk
  · intro hf k hk
    have hl := h.2 k hk
    exact hf ⟨k, by omega⟩ ⟨k + 1, hl⟩ ((arc_spec _ _ _).mpr ⟨k, hk, by simp⟩)

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
