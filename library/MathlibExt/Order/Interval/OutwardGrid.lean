/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort

/-!
# Expanding a real interval to finite rational coordinates

Nearest outward coordinates can enlarge a real interval without adding any new grid
point to its open interior. If the original interval has positive length, is bracketed by grid
points and contains no grid point strictly
inside, the enlarged interval is a gap between consecutive entries of the sorted grid.
-/

public section
namespace Finset

/-- **Outward rounding with no new grid points strictly inside.** If the real endpoints
lie between two members of a finite rational grid, round the left one down and the right
one up. Strict comparisons against the rounded endpoints imply strict comparisons against
the original endpoints for every grid coordinate. The endpoints themselves need not be
rational or belong to the grid.

Source: finite extremum argument proved here. -/
theorem rational_outward (E : Finset ℚ) {a b : ℚ} (ma : a ∈ E) (mb : b ∈ E) {l r : ℝ}
    (al : (a : ℝ) ≤ l) (rb : r ≤ (b : ℝ)) : ∃ u ∈ E, ∃ v ∈ E,
      a ≤ u ∧ (u : ℝ) ≤ l ∧ r ≤ (v : ℝ) ∧ v ≤ b ∧ ∀ q ∈ E,
        (u < q → l < (q : ℝ)) ∧ (q < v → (q : ℝ) < r) := by
  classical
  let L := E.filter (fun q : ℚ => (q : ℝ) ≤ l)
  let R := E.filter (fun q : ℚ => r ≤ (q : ℝ))
  have aL : a ∈ L := mem_filter.mpr ⟨ma,al⟩; have bR : b ∈ R := mem_filter.mpr ⟨mb,rb⟩
  let u := L.max' ⟨a,aL⟩; let v := R.min' ⟨b,bR⟩
  have hu := mem_filter.mp (L.max'_mem ⟨a,aL⟩); have hv := mem_filter.mp (R.min'_mem ⟨b,bR⟩)
  refine ⟨u,hu.1,v,hv.1,le_max' L _ aL,hu.2,hv.2,min'_le R _ bR,?_⟩
  intro q mq; constructor
  · intro h; by_contra! bad; exact h.not_ge (le_max' L _ (mem_filter.mpr ⟨mq,bad⟩))
  · intro h; by_contra! bad; exact h.not_ge (min'_le R _ (mem_filter.mpr ⟨mq,bad⟩))

variable {α : Type*} [LinearOrder α]

/-- **Adjacent gaps in a finite linear order**, in increasing order. Repeated values
have already been collapsed by the input finset. This emits one pair per adjacent
transition rather than trying every pair of grid coordinates.

Source: sorted adjacent-pair enumeration defined here. -/
@[expose] def consecutiveGaps (E : Finset α) : List (α × α) := E.sort.zip E.sort.tail

private theorem zip_gap {a b : α} (l : List α) (sorted : l.Pairwise (· < ·)) :
    (a,b) ∈ l.zip l.tail ↔ a ∈ l ∧ b ∈ l ∧ a < b ∧ ∀ q ∈ l, a < q → ¬q < b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp; grind
    | cons d l =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      obtain ⟨second,_⟩ := List.pairwise_cons.mp tail
      have cd := first d (.head _)
      simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq]
      have eq := ih tail; simp only [List.tail_cons,List.mem_cons] at eq; rw [eq]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨ma,mb,lt,clear⟩)
        · exact ⟨.inl rfl,.inr (.inl rfl),cd,by grind⟩
        · exact ⟨.inr ma,.inr mb,lt,by grind⟩
      · rintro ⟨ma,mb,lt,clear⟩
        rcases ma with rfl|ma
        · left; exact ⟨rfl,by grind⟩
        · right; exact ⟨ma,by grind,lt,by grind⟩

/-- **Membership criterion for a consecutive gap.** The returned pairs are precisely
the strictly increasing grid endpoints with no grid point in their open interval.

Source: proved here by induction along the sorted list. -/
theorem mem_consecutiveGaps {E : Finset α} {a b : α} : (a,b) ∈ E.consecutiveGaps ↔
    a ∈ E ∧ b ∈ E ∧ a < b ∧ ∀ q ∈ E, a < q → ¬q < b := by
  unfold consecutiveGaps; rw [zip_gap _ E.sortedLT_sort.pairwise]
  have mem (q : α) : q ∈ E.sort ↔ q ∈ E := E.mem_sort (· ≤ ·)
  constructor
  · rintro ⟨ma,mb,lt,clear⟩
    exact ⟨(mem _).mp ma,(mem _).mp mb,lt,fun q h => clear q ((mem _).mpr h)⟩
  · rintro ⟨ma,mb,lt,clear⟩
    exact ⟨(mem _).mpr ma,(mem _).mpr mb,lt,fun q h => clear q ((mem _).mp h)⟩

/-- **A compressed grid contributes at most one gap per point.** In particular, the
number of such intervals depends on the number of distinct coordinates, not the numeric
range of the endpoints.

Source: length of the adjacent zip computed here. -/
theorem length_consecutiveGaps (E : Finset α) : E.consecutiveGaps.length = E.card - 1 := by
  simp [consecutiveGaps,List.length_tail]

end Finset
