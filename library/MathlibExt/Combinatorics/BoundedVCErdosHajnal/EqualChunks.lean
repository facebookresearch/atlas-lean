/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Equal blocks inside label classes

A finite labeled set contains many disjoint blocks of a prescribed size on which the label is
constant. At most one incomplete block per label is lost.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem large_fiber {V L : Type*} [DecidableEq L] (S : Finset V) (f : V → L) {w : ℕ}
    (h : (S.image f).card * w < S.card) : ∃ l, w ≤ (S.filter fun v => f v = l).card := by
  obtain ⟨l, _, hl⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (t := S.image f) (fun v hv => mem_image_of_mem f hv) h
  exact ⟨l, hl.le⟩

/-- A set of size at least `(k + m) * w` using at most `m` labels contains `k` disjoint
monochromatic blocks of size `w`, for `w > 0`. -/
public theorem equal_chunks {V L : Type*} [DecidableEq L] (f : V → L)
    (k m w : ℕ) (hw : 0 < w) (S : Finset V) (hm : (S.image f).card ≤ m)
    (h : (k + m) * w ≤ S.card) : ∃ C : Finset (Finset V), C.card = k ∧
      (C : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ B ∈ C, B ⊆ S ∧ B.card = w ∧ ∃ l, ∀ v ∈ B, f v = l := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := large_fiber S f (w := w) (by
      have le := Nat.mul_le_mul_right w hm
      rw [Nat.succ_add, Nat.succ_mul, Nat.add_mul] at h
      omega)
    obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq hl
    have hsub := hB.trans (filter_subset _ S)
    obtain ⟨C, hC, hd, he⟩ := ih (S \ B) ((card_le_card (image_subset_image sdiff_subset)).trans hm)
      (by rw [card_sdiff_of_subset hsub, hcard]; rw [Nat.succ_add, Nat.succ_mul] at h; omega)
    have dis (D) (hD : D ∈ C) : Disjoint B D := disjoint_left.mpr fun v hv hv' =>
      (mem_sdiff.mp ((he D hD).1 hv')).2 hv
    have hn : B ∉ C := fun hb => by
      have e := disjoint_self.mp (dis B hb)
      simp [e] at hcard
      omega
    refine ⟨insert B C, by rw [card_insert_of_notMem hn, hC], ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hd, fun D hD _ => dis D hD⟩
    · intro D hD
      rcases mem_insert.mp hD with rfl | hD
      · exact ⟨hsub, hcard, l, fun v hv => (mem_filter.mp (hB hv)).2⟩
      · exact ⟨(he D hD).1.trans sdiff_subset, (he D hD).2⟩

end MathlibExt.Combinatorics.PureBlocks
