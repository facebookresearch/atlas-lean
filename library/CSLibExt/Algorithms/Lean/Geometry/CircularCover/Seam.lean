/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Chain
import Mathlib.Data.Finset.Max

/-!
# Reduce the seam to at most two purchased arc IDs

Cut at zero. Among selected seam-crossing arcs only the longest prefix and the longest
suffix are needed to cover their union. These two pieces may come from *different*
original arcs. Enumerating a single fixed seam arc can therefore miss the optimum.
The ID set of the pair is a singleton if both roles are played by the same arc.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset
variable {n : ℕ}

/-- **Whole-circle coverage of a selected subfamily**, measured at every real point of
the additive circle. Indices, not arc values, are the purchased objects.

Source: deterministic geometric coverage model defined here. -/
@[expose] def Covers (A : Fin n → Arc) (S : Finset (Fin n)) :=
  ∀ z : AddCircle (1 : ℝ), ∃ i ∈ S, z ∈ (A i).region

/-- **A seam selection and the gap remaining for ordinary intervals.** Its left and
right numbers need not be in increasing order: overlapping seam pieces can already cover
the whole circle.

Source: two-extreme reduction developed here. -/
abbrev Anchor (n : ℕ) := Finset (Fin n) × ℚ × ℚ

/-- **All candidate seam choices.** Enumerate the empty selection and the ordered
pairs of seam IDs (repetitions allowed). Charge their set of IDs, not their roles in the
pair. A whole-circle arc contributes both prefix and suffix.

Source: polynomial-size candidate family for the endpoint reduction here. -/
@[expose] def anchors (A : Fin n → Arc) : List (Anchor n) :=
  let wrap := (List.finRange n).filter (fun i => (A i).seam)
  (∅,0,1)::(wrap.product wrap).map (fun (i,j) => ({i,j},(A i).stop,(A j).start))

private theorem cases_anchor {A : Fin n → Arc} {z : Anchor n} (m : z ∈ anchors A) :
    z = (∅,0,1) ∨ ∃ i j, (A i).seam = true ∧ (A j).seam = true ∧
      z = ({i,j},(A i).stop,(A j).start) := by
  rcases List.mem_cons.mp m with eq|rest
  · exact .inl eq
  · obtain ⟨⟨i,j⟩,h,rfl⟩ := List.mem_map.mp rest
    exact .inr ⟨i,j,(List.mem_filter.mp (List.mem_product.mp h).1).2,
    (List.mem_filter.mp (List.mem_product.mp h).2).2,rfl⟩

/-- **Attaching any candidate seam pair to a cover of its gap is sound.** The gap can
be empty and either or both IDs can be the same. Every selected seam ID remains distinct
from the nonwrapping chain constructed by the line optimizer.

Source: seam reconstruction proved here by the right-neighborhood coverage criterion. -/
theorem anchored_cover {A : Fin n → Arc} {z : Anchor n} (m : z ∈ anchors A) {S : Finset (Fin n)}
    (span : Across A z.2.1 z.2.2 S) : Covers A (z.1 ∪ S) := by
  rw [Covers,covered_iff]; intro p mp lo hi
  have inside (x y : ℚ) (s : Across A x y S) (l : x ≤ p) (r : p < y) : ∃ i ∈ S, (A i).ahead p := by
    obtain ⟨i,h,ord,left,right⟩ := s p mp l r; exact ⟨i,h,by simp [Arc.ahead,ord,left,right]⟩
  rcases cases_anchor m with rfl|⟨i,j,wi,wj,rfl⟩
  · simpa using inside _ _ span lo hi
  · by_cases front : p < (A i).stop
    · exact ⟨i,mem_union_left _ (mem_insert_self ..),by simp [Arc.ahead,wi,front]⟩
    by_cases back : (A j).start ≤ p
    · exact ⟨j,mem_union_left _ (by simp),by simp [Arc.ahead,wj,back]⟩
    obtain ⟨k,h,ok⟩ := inside _ _ span (le_of_not_gt front) (lt_of_not_ge back)
    exact ⟨k,mem_union_right _ h,ok⟩

private theorem coords {a : Arc} (ok : a.valid = true) : 0 ≤ a.stop ∧ a.start ≤ 1 := by
  cases a with
  | whole => simp [Arc.stop,Arc.start]
  | span l r => simp only [Arc.valid,decide_eq_true_eq] at ok; exact ⟨ok.2.2.1,ok.2.1.le⟩

/-- **Extract two sufficient seam extremes from any covering subfamily.** All obligations
between their prefix and suffix are met by ordinary arcs of the competitor outside the
selected anchors. The statement is about the given family, not an assumption that its
arcs are disjoint, inclusion-minimal, or use only one arc across zero.

Source: extremal endpoint argument proved here for the deterministic circle-cover problem. -/
theorem anchors_complete {A : Fin n → Arc} (valid : ∀ i, (A i).valid = true) {F : Finset (Fin n)}
    (cover : Covers A F) : ∃ z ∈ anchors A, z.1 ⊆ F ∧ Across A z.2.1 z.2.2 (F \ z.1) := by
  have all := (covered_iff A F).mp cover; let W := F.filter (fun i => (A i).seam = true)
  by_cases ne : W.Nonempty
  · obtain ⟨i,mi,top⟩ := W.exists_max_image (fun i => (A i).stop) ne
    obtain ⟨j,mj,bot⟩ := W.exists_min_image (fun i => (A i).start) ne
    obtain ⟨fi,wi⟩ := mem_filter.mp mi; obtain ⟨fj,wj⟩ := mem_filter.mp mj
    let z : Anchor n := ({i,j},(A i).stop,(A j).start)
    refine ⟨z,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i,j),?_,rfl⟩),?_,?_⟩
    · exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,wi⟩,
        List.mem_filter.mpr ⟨List.mem_finRange _,wj⟩⟩
    · exact insert_subset fi (singleton_subset_iff.mpr fj)
    · intro p mp l r; obtain ⟨k,mk,ok⟩ := all p mp (((coords (valid i)).1).trans l)
        (r.trans_le (coords (valid j)).2)
      have no : (A k).seam = false := by
        by_contra! yes; have mem : k ∈ W := mem_filter.mpr ⟨mk,by simpa using yes⟩
        have a := top _ mem; have b := bot _ mem
        have wrap := (mem_filter.mp mem).2; unfold Arc.ahead at ok; rw [ite_eq_left wrap] at ok
        rcases ok with h|h
        · exact h.not_ge (a.trans l)
        · exact r.not_ge (b.trans h)
      have ki : k ≠ i := fun eq => by subst k; simp [wi] at no
      have kj : k ≠ j := fun eq => by subst k; simp [wj] at no
      exact ⟨k,mem_sdiff.mpr ⟨mk,by simp [z,ki,kj]⟩,no,by simpa [Arc.ahead,no] using ok⟩
  · refine ⟨(∅,0,1),.head _,empty_subset _,?_⟩; intro p mp l r
    obtain ⟨k,mk,ok⟩ := all p mp l r
    have no : (A k).seam = false := by
      by_contra! yes; exact ne ⟨k,mem_filter.mpr ⟨mk,by simpa using yes⟩⟩
    exact ⟨k,by simpa using mk,no,by simpa [Arc.ahead,no] using ok⟩

/-- **Every residual search starts at a grid coordinate.** Even in the empty-anchor
case the coordinate zero is included in the compression.

Source: direct consequence of the indexed seam construction here. -/
theorem anchor_grid {A : Fin n → Arc} {z : Anchor n} (m : z ∈ anchors A) : z.2.1 ∈ grid A := by
  rcases cases_anchor m with rfl|⟨i,j,_,_,rfl⟩ <;> simp [grid]


/-- **Every ID in an anchor really is a seam arc.** In particular an interval chosen
by the ordinary gap solver cannot also be charged as an anchor.

Source: disjointness invariant of the two-role construction here. -/
theorem anchor_seam {A : Fin n → Arc} {z : Anchor n} (m : z ∈ anchors A) :
    ∀ i ∈ z.1, (A i).seam = true := by
  rcases cases_anchor m with rfl|⟨i,j,wi,wj,rfl⟩
  · simp
  · intro k mk; change k ∈ ({i,j} : Finset _) at mk; simp only [mem_insert,mem_singleton] at mk
    rcases mk with rfl|rfl
    · exact wi
    · exact wj


/-- **At most two different IDs contribute a selected seam prefix or suffix.** This
counts purchases rather than the two roles; one arc filling both counts just once.

Source: size invariant of the extremal seam construction proved here. -/
theorem anchor_card {A : Fin n → Arc} {z : Anchor n} (m : z ∈ anchors A) : z.1.card ≤ 2 := by
  rcases cases_anchor m with rfl|⟨i,j,_,_,rfl⟩
  · simp
  · by_cases eq : i = j <;> simp [eq]

end Cslib.Algorithms.Lean.CircularCover
