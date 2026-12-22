/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.OpenBinScore
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Packing distinct item occurrences with one open bin

The head is the only open bin. Appending an occurrence either adds it there or opens a
new bin. The packing witness remembers original IDs, not just sizes. Two equal-sized
occurrences may occupy different bins; a zero-sized item still needs an actual bin.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Finset OpenBinScore
variable {ι : Type*} [DecidableEq ι]

/-- **Lists of bins of item IDs.** `Bins ι` is the type of lists of bins, each a list of IDs in `ι`;
the first bin is treated as the open one.

Source: occurrence-level witness for the bin packing objective. -/
abbrev Bins (ι : Type*) := List (List ι)

/-- **Total size of one bin.** `load w b` is the sum of `w i` over the IDs `i` in `b`.

Source: sum-of-sizes capacity constraint. -/
def load (w : ι → ℕ) (b : List ι) := (b.map w).sum

/-- **Valid indexed packing of a specified subset.** `Packs w C S bs` holds when the IDs in `bs` are
pairwise distinct, their set is `S`, and every bin is nonempty with load at most `C`.

Source: indexed version here of the bin packing feasibility criterion. -/
def Packs (w : ι → ℕ) (C : ℕ) (S : Finset ι) (bs : Bins ι) :=
  bs.flatten.Nodup ∧ bs.flatten.toFinset = S ∧ ∀ b ∈ bs, b ≠ [] ∧ load w b ≤ C

/-- **Current load.** `active w bs` is the load of the first bin of `bs`, or `0` if `bs` is empty.

Source: active-bin coordinate here. -/
def active (w : ι → ℕ) : Bins ι → ℕ | [] => 0 | b::_ => load w b

-- On a valid packing the active load is at most capacity, so this compares bin count first and
-- active load second. The function does not check validity.
/-- **Numeric rank of the bin lists.** `rank w C bs = key C bs.length (active w bs)`.

Source: `OpenBinScore.key`. -/
def rank (w : ι → ℕ) (C : ℕ) (bs : Bins ι) := key C bs.length (active w bs)

-- The update does not check that the item fits by itself or that the ID is fresh; those are
-- hypotheses of `packs_put`.
/-- **Extend by one identified occurrence.** `put w C i [] = [[i]]`; otherwise, with first bin `b`
and remaining bins `bs`, `put` gives `(i :: b) :: bs` if `load w b + w i ≤ C`, and `[i] :: b :: bs`
if not.

Source: witness-producing extension for the offline subset recurrence here. -/
def put (w : ι → ℕ) (C : ℕ) (i : ι) : Bins ι → Bins ι
  | [] => [[i]]
  | b::bs => if load w b + w i ≤ C then (i::b)::bs else [i]::b::bs

/-- **A valid packing's active load is within capacity.** If `Packs w C S bs`, then
`active w bs ≤ C`.

Source: projection of `Packs`. -/
theorem active_le {w : ι → ℕ} {C S bs} (p : Packs w C S bs) : active w bs ≤ C := by
  cases bs with | nil => exact Nat.zero_le _ | cons b bs => exact (p.2.2 _ (.head _)).2

omit [DecidableEq ι] in
private theorem shape (w : ι → ℕ) (C i bs) :
    ((put w C i bs).length,active w (put w C i bs)) = next C (w i) bs.length (active w bs) := by
  cases bs with
  | nil => simp [put,active,load,next]
  | cons b bs =>
    by_cases room : load w b + w i ≤ C
    · simp only [put,ite_eq_left room,active,List.length_cons,next,Nat.succ_ne_zero,
        false_or,ite_eq_right (Nat.not_lt.mpr room),Prod.mk.injEq,true_and]
      simp [load,Nat.add_comm]
    · simp only [put,ite_eq_right room,active,List.length_cons,next,Nat.succ_ne_zero,
        false_or,ite_eq_left (Nat.lt_of_not_ge room)]
      simp [load]

/-- **Adding a fresh individually fitting item preserves exact coverage and capacity.** If
`Packs w C S bs`, `i ∉ S` and `w i ≤ C`, then `Packs w C (insert i S) (put w C i bs)`.

Source: reconstruction invariant of the subset update. -/
theorem packs_put {w : ι → ℕ} {C S bs} (p : Packs w C S bs) {i} (fresh : i ∉ S) (fit : w i ≤ C) :
    Packs w C (insert i S) (put w C i bs) := by
  obtain ⟨nd,ids,valid⟩ := p
  have newID : i ∉ bs.flatten := fun m => fresh (ids ▸ List.mem_toFinset.mpr m)
  have flat : (put w C i bs).flatten = i :: bs.flatten := by
    cases bs <;> simp [put]; split <;> simp
  refine ⟨flat ▸ List.nodup_cons.mpr ⟨newID,nd⟩,by rw [flat,List.toFinset_cons,ids],?_⟩
  cases bs with
  | nil => simpa [put,load] using fit
  | cons b bs =>
    rw [put]; split
    next room =>
      intro B m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨List.cons_ne_nil _ _,by simpa [load,Nat.add_comm] using room⟩
      · exact valid B (.tail _ m)
    next =>
      intro B m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨List.cons_ne_nil _ _,by simpa [load] using fit⟩
      · exact valid B m

-- This concerns the actual reconstructed packings rather than pairs of counts alone.
/-- **Rank dominance persists under one more item.** If `Packs w C S bs`, `Packs w C T ds`,
`w i ≤ C` and `rank w C bs ≤ rank w C ds`, then `rank w C (put w C i bs) ≤ rank w C (put w C i ds)`.

Source: witness-level form of `OpenBinScore.next_mono`. -/
theorem put_mono {w : ι → ℕ} {C i S bs T ds} (a : Packs w C S bs) (b : Packs w C T ds)
    (fit : w i ≤ C) (le : rank w C bs ≤ rank w C ds) :
    rank w C (put w C i bs) ≤ rank w C (put w C i ds) := by
  have eq (l : Bins ι) : rank w C (put w C i l) =
      key C (next C (w i) l.length (active w l)).1 (next C (w i) l.length (active w l)).2 :=
    congrArg (fun p : ℕ × ℕ => key C p.1 p.2) (shape w C i l)
  rw [eq,eq]; exact next_mono fit (active_le a) (active_le b) le

end Cslib.Algorithms.Lean.OfflinePacking
