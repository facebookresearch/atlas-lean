/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Card

/-!
# Row counters for the truncated hexagonal Slither Link reduction

Use a column for every occurrence, not every number below the binary universe bound.
A repeated label gives interchangeable columns. Each row must receive exactly one signal,
so a solution never needs to select two occurrences of the same label.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet

/-- The dummy label ensures that even an empty row is checked by a nonempty circuit. -/
def labels (a : ExactHittingSetInstance) : List ℕ := a.1 :: a.2.flatten

/-- Whether column `j` contributes its bit to the counter in row `i`. -/
def hit (a : ExactHittingSetInstance) (i j : ℕ) : Bool :=
  decide ((labels a).getD j a.1 ∈ a.2.getD i [])

/-- A column signal passes unchanged to the next row. A row signal runs from zero to one,
adding the column signal at each incidence, with no overflow. -/
def Counters (a : ExactHittingSetInstance) : Prop :=
  ∃ row col : ℕ → ℕ → Bool, ∀ i < a.2.length,
    row i 0 = false ∧ row i (labels a).length = true ∧
    ∀ j < (labels a).length, col (i + 1) j = col i j ∧
      (row i (j + 1)).toNat = (row i j).toNat + (hit a i j && col i j).toNat

private theorem one_iff {l : List ℕ} (h : l.Nodup) (p : ℕ → Bool) :
    (l.filter p).length = 1 ↔ ∃! x, x ∈ l ∧ p x = true := by
  rw [← List.toFinset_card_of_nodup (h.filter p), Finset.card_eq_one]
  simp only [Finset.ext_iff, List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (hx x).mpr rfl, fun y hy => (hx y).mp hy⟩,
    fun ⟨x, hx, hu⟩ => ⟨x, fun y => ⟨hu y, fun e => e.symm ▸ hx⟩⟩⟩

private def tally (a : ExactHittingSetInstance) (b : ℕ → Bool) (i j : ℕ) : ℕ :=
  ((List.range j).filter fun k => hit a i k && b k).length

private theorem step (a : ExactHittingSetInstance) (b : ℕ → Bool) (i j : ℕ) :
    tally a b i (j + 1) = tally a b i j + (hit a i j && b j).toNat := by
  unfold tally
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : hit a i j && b j <;> simp [h]

private theorem counters_iff (a : ExactHittingSetInstance) :
    Counters a ↔ ∃ b : ℕ → Bool, ∀ i < a.2.length, tally a b i (labels a).length = 1 := by
  constructor
  · rintro ⟨r, c, H⟩
    refine ⟨c 0, fun i hi => ?_⟩
    have hc (j : ℕ) (hj : j < (labels a).length) : c i j = c 0 j := by
      induction i with
      | zero => rfl
      | succ i ih => rw [((H i (by omega)).2.2 j hj).1, ih (by omega)]
    have hr (j : ℕ) (hj : j ≤ (labels a).length) : tally a (c 0) i j = (r i j).toNat := by
      induction j with
      | zero => simp [tally, (H i hi).1]
      | succ j ih => rw [step, ih (by omega), ((H i hi).2.2 j hj).2, hc j hj]
    rw [hr _ le_rfl, (H i hi).2.1]; rfl
  · rintro ⟨b, H⟩
    refine ⟨fun i j => decide (tally a b i j = 1), fun _ => b, fun i hi => ?_⟩
    have h (j : ℕ) (hj : j ≤ (labels a).length) :
        (decide (tally a b i j = 1)).toNat = tally a b i j := by
      have hmono : Monotone (tally a b i) := monotone_nat_of_le_succ fun k => by
        rw [step]; omega
      have := hmono hj
      rw [H i hi] at this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with e | e <;> rw [e] <;> rfl
    exact ⟨by simp [tally], by simp [H i hi], fun j hj =>
      ⟨rfl, by rw [h _ hj, h _ (by omega), step]⟩⟩

private theorem tally_one (a : ExactHittingSetInstance) (b : ℕ → Bool) (i : ℕ) :
    tally a b i (labels a).length = 1 ↔
      ∃! j, j < (labels a).length ∧ (labels a).getD j a.1 ∈ a.2.getD i [] ∧ b j = true := by
  simp only [tally, one_iff List.nodup_range, List.mem_range, hit, Bool.and_eq_true,
    decide_eq_true_eq]

/-- **Exact hitting by row counters.** On a well-formed input the bit counters have a
consistent assignment exactly when a subset of the universe hits each row exactly once. -/
theorem counters_iff_feasible (a : ExactHittingSetInstance) (ha : WellFormed a) :
    Counters a ↔ ExactHittingSetFeasible a := by
  rw [counters_iff]
  let f := fun j => (labels a).getD j a.1
  have row (i : ℕ) (hi : i < a.2.length) : a.2.getD i [] ∈ a.2 := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  constructor
  · rintro ⟨b, H⟩
    let W := (Finset.range a.1).filter fun x => ∃ j < (labels a).length, f j = x ∧ b j
    refine ⟨W, fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1, fun s hs => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [← List.getD_eq_getElem _ [] hi, one_iff (ha _ (row i hi)).1]
    obtain ⟨j, ⟨hj, hjs, hb⟩, hu⟩ := (tally_one a b i).mp (H i hi)
    refine ⟨f j, ⟨hjs, decide_eq_true <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((ha _ (row i hi)).2 _ hjs), j, hj, rfl, hb⟩⟩, ?_⟩
    rintro x ⟨hx, hxW⟩
    obtain ⟨k, hk, rfl, hbk⟩ := (Finset.mem_filter.mp (of_decide_eq_true hxW)).2
    exact congrArg f (hu k ⟨hk, hx, hbk⟩)
  · rintro ⟨W, _, H⟩
    refine ⟨fun j => decide (f j ∈ W ∧ (labels a).idxOf (f j) = j), fun i hi => ?_⟩
    rw [tally_one]
    obtain ⟨x, ⟨hx, hxW⟩, hu⟩ := (one_iff (ha _ (row i hi)).1 _).mp (H _ (row i hi))
    have hmem : x ∈ labels a := List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, row i hi, hx⟩)
    have hj := List.idxOf_lt_length_of_mem hmem
    have he : f ((labels a).idxOf x) = x := by
      unfold f; rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf hj]
    refine ⟨(labels a).idxOf x, ⟨hj, ?_, decide_eq_true ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf hj]; exact hx
    · rw [he]; exact ⟨of_decide_eq_true hxW, rfl⟩
    · rintro k ⟨_, hk, hbk⟩
      obtain ⟨hW, heq⟩ := of_decide_eq_true hbk
      rw [hu (f k) ⟨hk, decide_eq_true hW⟩] at heq
      exact heq.symm

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
