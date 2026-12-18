/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Layers
public import CSLibExt.Algorithms.Lean.Online.BinPacking.Basic
public import MathlibExt.Data.List.LiftGroupedPerm
public import Mathlib.Data.List.FinRange

/-!
# Original IDs and size-based bin packing

Map bins of original input positions to their sizes to obtain the repository's existing
`IsPacking` witness. In the other direction, label any size-based packing by original
occurrences and remove its empty bins. Duplicate sizes need no artificial ordering or
distinctness assumption.
-/

public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Finset Online.BinPacking

/-- **Read the sizes in each original-ID bin.** `sizes items bs` replaces each ID `i` in each bin of
`bs` by `items[i]`, keeping the bins and their order.

Source: projection onto `Online.BinPacking.IsPacking` here. -/
@[expose] def sizes (items : List ℕ) (bs : Bins (Fin items.length)) := bs.map (List.map items.get)

private theorem read_all (items : List ℕ) : (List.finRange items.length).map items.get = items := by
  apply List.ext_getElem <;> simp

-- The flattened sizes permute the input with multiplicity; distinct labels with the same size
-- remain counted.
/-- **A full indexed witness is a packing in the existing sense.** If `Packs items.get C univ bs`,
then `sizes items bs` is a packing of `items` at capacity `C` in the sense of `IsPacking`.

Source: `Online.BinPacking.isPacking_iff` and the original-ID invariant here. -/
theorem isPacking_sizes (items : List ℕ) (C : ℕ) {bs : Bins (Fin items.length)}
    (h : Packs items.get C univ bs) : IsPacking items C (sizes items bs) := by
  have perm : bs.flatten.Perm (List.finRange items.length) :=
    (List.perm_ext_iff_of_nodup h.1 (List.nodup_finRange _)).mpr fun i => by
      have m : i ∈ bs.flatten.toFinset := h.2.1 ▸ mem_univ _; simpa using List.mem_toFinset.mp m
  refine ⟨?_,?_⟩
  · unfold sizes; rw [← List.map_flatten]
    exact (perm.map items.get).trans (List.Perm.of_eq (read_all items))
  · intro b m; obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m; exact (h.2.2 _ mt).2

private theorem flatten_filter {α : Type*} (bs : List (List α)) :
    (bs.filter (fun b => !b.isEmpty)).flatten = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

-- Empty bins are harmless because removing them changes neither flattened contents nor any load.
/-- **Lift every size packing to an occupied-bin occurrence witness with no more bins.** For every
packing `bins` of `items` at capacity `C` in the sense of `IsPacking`, empty bins allowed, there is
`bs` with `Packs items.get C univ bs` and at most as many bins as `bins`.

Source: `List.lift_grouped_perm` and the existing `IsPacking` predicate. -/
theorem lift_packing (items : List ℕ) (C : ℕ) (bins : List (List ℕ)) (h : IsPacking items C bins) :
    ∃ bs : Bins (Fin items.length), Packs items.get C univ bs ∧ bs.length ≤ bins.length := by
  have perm : bins.flatten.Perm ((List.finRange items.length).map items.get) :=
    h.1.trans (List.Perm.of_eq (read_all items).symm)
  obtain ⟨l,ordered,eq⟩ := List.lift_grouped_perm items.get (List.finRange _) bins perm
  let bs := l.filter (fun b => !b.isEmpty); have flat : bs.flatten = l.flatten := flatten_filter l
  have nd := ordered.nodup_iff.mpr (List.nodup_finRange items.length)
  refine ⟨bs,⟨flat ▸ nd,?_,?_⟩,?_⟩
  · ext i; simp only [List.mem_toFinset,mem_univ,iff_true]; rw [flat]
    exact ordered.mem_iff.mpr (List.mem_finRange _)
  · intro b mb; obtain ⟨ml,occupied⟩ := List.mem_filter.mp mb
    have has : b.map items.get ∈ bins := eq ▸ List.mem_map_of_mem ml
    exact ⟨by simpa using occupied,h.2 _ has⟩
  · have len := congrArg List.length eq; simp only [List.length_map] at len
    exact (List.length_filter_le ..).trans_eq len

-- This includes a zero-sized occurrence when the bin capacity is zero.
/-- **Every packed occurrence fits individually.** If `items` has a packing at capacity `C` in the
sense of `IsPacking`, then every item is at most `C`.

Source: nonnegative summands of a capacity-bounded bin in `IsPacking`. -/
theorem fits_of_packing {items : List ℕ} {C bins} (ok : IsPacking items C bins) :
    ∀ a ∈ items, a ≤ C := by
  intro a ma; obtain ⟨b,mb,m⟩ := List.mem_flatten.mp (ok.1.mem_iff.mpr ma)
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) a m).trans (ok.2 _ mb)

end Cslib.Algorithms.Lean.OfflinePacking
