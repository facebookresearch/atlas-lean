/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MulRF
public import Mathlib.Order.Filter.Extr

/-!
# Equivalence of MulRF, reduced RF, and maximum split support

This module proves that for any finite profile `P` of multi-labelled unrooted trees (possibly
unresolved) and any candidate binary species tree `T`, the following three optimisations agree:

1. minimising the sum of edit distances `editDistance (P i) U` (internal edge contractions and
   inverse refinements from `P i` to the star-extended restriction of `U`),
2. minimising the sum of reduced Robinson–Foulds distances `reducedRF (P i) U`, and
3. maximising the sum of shared induced bipartitions
   `(restrictedSplits (P i) U ∩ inducedSplits (P i)).card`.

## Main results

* `Phylogenetics.MulRF.editGraph_dist_eq_card_symmDiff`: the distance in `editGraph` between two
  valid trees equals the cardinality of the symmetric difference of their internal split sets.
* `Phylogenetics.MulRF.optimalMulRF_iff_reducedRF_iff_maximumSupport`: equivalence of the three
  optimality criteria over all unrooted binary species trees on `S`.

## References

* [E. K. Molloy and T. Warnow, *FastMulRFS: fast and accurate species tree estimation under
  generic gene duplication and loss models* (§§2.2–2.4, Definition 1, Theorem 2 and appendix
  Lemma 13) (not read; unverified)][molloy2020fastmulrfs].
-/

@[expose] public section

namespace Phylogenetics.MulRF

open Finset MajorityRulePlus MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

/-! ### Graph distance in `editGraph` -/

private lemma symmDiff_subset_symmDiff_union {α : Type*} [DecidableEq α]
    (A B C : Finset α) : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
  intro x hx
  simp only [mem_symmDiff, mem_union] at hx ⊢
  tauto

private lemma card_symmDiff_triangle {α : Type*} [DecidableEq α]
    (A B C : Finset α) : (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card :=
  (card_le_card (symmDiff_subset_symmDiff_union A B C)).trans (card_union_le _ _)

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hEq : A ∆ B = (A \ B) ∪ (B \ A) := by
    ext x; simp [mem_symmDiff, mem_union, mem_sdiff]
  have hdisj : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  rw [hEq, card_union_of_disjoint hdisj]
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  omega

private lemma editGraph_reachable {α : Type} [Fintype α] [DecidableEq α]
    {L : Finset α} {a : α} {F H : Finset (Finset α)}
    (hF : IsTreeOn L a F) (hH : IsTreeOn L a H) :
    (editGraph L a).Reachable ⟨F, hF⟩ ⟨H, hH⟩ :=
  (reachesStar F hF).trans (reachesStar H hH).symm

private lemma editGraph_adj_card_symmDiff_le_one {α : Type} [Fintype α] [DecidableEq α]
    {L : Finset α} {a : α} {u v : {F // IsTreeOn L a F}}
    (h : (editGraph L a).Adj u v) : (u.val ∆ v.val).card ≤ 1 := by
  rw [editGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨A, _, hEq⟩ | ⟨A, _, hEq⟩
  · rw [hEq]
    have hsub : u.val ∆ u.val.erase A ⊆ {A} := by
      intro x hx
      simp only [mem_symmDiff, mem_erase, mem_singleton] at hx ⊢
      tauto
    exact (card_le_card hsub).trans (by simp)
  · rw [hEq]
    have hsub : v.val.erase A ∆ v.val ⊆ {A} := by
      intro x hx
      simp only [mem_symmDiff, mem_erase, mem_singleton] at hx ⊢
      tauto
    exact (card_le_card hsub).trans (by simp)

private lemma card_symmDiff_le_walk_length {α : Type} [Fintype α] [DecidableEq α]
    {L : Finset α} {a : α} {u v : {F // IsTreeOn L a F}}
    (w : (editGraph L a).Walk u v) : (u.val ∆ v.val).card ≤ w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i u₁ v₁ w₁
    have hstep := editGraph_adj_card_symmDiff_le_one h
    have htri := card_symmDiff_triangle u₁.val v₁.val w₁.val
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma editGraph_dist_le_of_subset {α : Type} [Fintype α] [DecidableEq α]
    {L : Finset α} {a : α} {K F : Finset (Finset α)}
    (hF : IsTreeOn L a F) (hsub : K ⊆ F) :
    (editGraph L a).dist ⟨F, hF⟩ ⟨K, valid_subset hF hsub⟩ ≤ (F \ K).card := by
  suffices ∀ n (F : Finset (Finset α)) (hF : IsTreeOn L a F) (hsub : K ⊆ F),
      (F \ K).card = n → (editGraph L a).dist ⟨F, hF⟩ ⟨K, valid_subset hF hsub⟩ ≤ n from
    this _ F hF hsub rfl
  intro n
  induction n with
  | zero =>
    intro F hF hsub hcard
    have hEq : F = K :=
      le_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hcard)) hsub
    subst hEq
    simp
  | succ n ih =>
    intro F hF hsub hcard
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < (F \ K).card)
    obtain ⟨hAF, hAK⟩ := mem_sdiff.mp hA
    have hF' : IsTreeOn L a (F.erase A) := valid_subset hF (erase_subset A F)
    have hsub' : K ⊆ F.erase A := fun x hx => mem_erase.mpr ⟨fun e => hAK (e ▸ hx), hsub hx⟩
    have hcard' : (F.erase A \ K).card = n := by
      have hEq : F.erase A \ K = (F \ K).erase A := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [hEq, card_erase_of_mem hA, hcard]; omega
    have hadj : (editGraph L a).Adj ⟨F, hF⟩ ⟨F.erase A, hF'⟩ := by
      rw [editGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun e => notMem_erase A F ?_, Or.inl ⟨A, hAF, rfl⟩⟩
      exact (show F = F.erase A from congrArg Subtype.val e) ▸ hAF
    have hstep := ih (F.erase A) hF' hsub' hcard'
    obtain ⟨w, hw⟩ := (editGraph_reachable hF' (valid_subset hF hsub)).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj w)
    simp only [SimpleGraph.Walk.length_cons, hw] at hle
    omega

/-- In `editGraph`, the shortest-path distance between any two valid trees on `L` with anchor `a`
equals the cardinality of the symmetric difference of their internal split sets. -/
theorem editGraph_dist_eq_card_symmDiff {α : Type} [Fintype α] [DecidableEq α]
    {L : Finset α} {a : α} {F H : Finset (Finset α)}
    (hF : IsTreeOn L a F) (hH : IsTreeOn L a H) :
    (editGraph L a).dist ⟨F, hF⟩ ⟨H, hH⟩ = (F ∆ H).card := by
  apply le_antisymm
  · let K := F ∩ H
    have hKF : K ⊆ F := inter_subset_left
    have hKH : K ⊆ H := inter_subset_right
    have hK : IsTreeOn L a K := valid_subset hF hKF
    obtain ⟨w₁, hw₁⟩ := (editGraph_reachable hF hK).exists_walk_length_eq_dist
    obtain ⟨w₂, hw₂⟩ := (editGraph_reachable hH hK).exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (w₁.append w₂.reverse)
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw₁, hw₂] at hle
    have h₁ := editGraph_dist_le_of_subset hF hKF
    have h₂ := editGraph_dist_le_of_subset hH hKH
    have hsd : (F \ K).card + (H \ K).card = (F ∆ H).card := by
      have h1 : F \ K = F \ H := by ext x; simp [K]
      have h2 : H \ K = H \ F := by ext x; simp [K]
      have hdisj : Disjoint (F \ H) (H \ F) :=
        disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
      rw [h1, h2, ← card_union_of_disjoint hdisj]
      congr 1
    omega
  · obtain ⟨w, hw⟩ := (editGraph_reachable hF hH).exists_walk_length_eq_dist
    rw [← hw]
    exact card_symmDiff_le_walk_length w

/-! ### Relating `expand`, `reducedSplits`, and `inducedSplits` -/

section TreeLift

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
variable (M : InputTree (S × X))

private def liftSide (A : Finset S) : Finset (S × X) :=
  M.leaves.filter fun p => p.1 ∈ A

private lemma liftSide_inter_obs (A : Finset S) :
    liftSide M (A ∩ M.leaves.image Prod.fst) = liftSide M A := by
  ext p
  simp only [liftSide, mem_filter, mem_inter]
  constructor
  · rintro ⟨hp, hA, _⟩; exact ⟨hp, hA⟩
  · rintro ⟨hp, hA⟩; exact ⟨hp, hA, mem_image_of_mem Prod.fst hp⟩

private lemma image_fst_liftSide {A : Finset S} (hA : A ⊆ M.leaves.image Prod.fst) :
    (liftSide M A).image Prod.fst = A := by
  ext s
  simp only [mem_image, liftSide, mem_filter]
  constructor
  · rintro ⟨p, ⟨_, hs⟩, rfl⟩; exact hs
  · intro hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (hA hs)
    exact ⟨p, ⟨hp, hs⟩, rfl⟩

private lemma liftSide_injOn :
    Set.InjOn (liftSide M) {A : Finset S | A ⊆ M.leaves.image Prod.fst} := by
  intro A hA B hB hEq
  rw [← image_fst_liftSide M hA, ← image_fst_liftSide M hB, hEq]

private lemma liftSide_mem_separating_iff {A : Finset S} (hA : A ⊆ M.leaves.image Prod.fst) :
    Disjoint ((liftSide M A).image Prod.fst) ((M.leaves \ liftSide M A).image Prod.fst) := by
  rw [image_fst_liftSide M hA]
  refine disjoint_left.mpr fun s hs hrest => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hrest
  obtain ⟨hpL, hnp⟩ := mem_sdiff.mp hp
  exact hnp (mem_filter.mpr ⟨hpL, hs⟩)

private lemma eq_liftSide_of_mem_separating {B : Finset (S × X)}
    (hB : B ⊆ M.leaves)
    (hsep : Disjoint (B.image Prod.fst) ((M.leaves \ B).image Prod.fst)) :
    B = liftSide M (B.image Prod.fst) := by
  ext p
  simp only [liftSide, mem_filter]
  constructor
  · intro hp; exact ⟨hB hp, mem_image_of_mem Prod.fst hp⟩
  · rintro ⟨hpL, hpf⟩
    by_contra hnp
    exact disjoint_left.mp hsep hpf (mem_image_of_mem Prod.fst (mem_sdiff.mpr ⟨hpL, hnp⟩))

private lemma expand_eq_image_liftSide (U : UnrootedBinaryTree S) :
    expand M (clusterSet U M.anchor.1) =
      ((restrictedSplits M U).image (liftSide M)).filter
        fun B => 2 ≤ B.card ∧ 2 ≤ (M.leaves \ B).card := by
  ext B
  simp only [expand, restrictedSplits, liftSide, mem_filter, mem_image, mem_erase]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hsize⟩
    refine ⟨⟨A ∩ M.leaves.image Prod.fst, ⟨?_, A, hA, rfl⟩, ?_⟩, hsize⟩
    · intro hempty
      have h0 : (M.leaves.filter fun p => p.1 ∈ A).card = 0 := by
        rw [show (M.leaves.filter fun p => p.1 ∈ A) = liftSide M A from rfl,
          ← liftSide_inter_obs M A, hempty]
        simp [liftSide]
      omega
    · exact liftSide_inter_obs M A
  · rintro ⟨⟨D, ⟨_, A, hA, rfl⟩, rfl⟩, hsize⟩
    exact ⟨⟨A, hA, (liftSide_inter_obs M A).symm⟩, hsize⟩

private lemma restrictedSplits_subset_powerset (U : UnrootedBinaryTree S) :
    restrictedSplits M U ⊆ (M.leaves.image Prod.fst).powerset := by
  intro A hA
  simp only [restrictedSplits, mem_erase, mem_image] at hA
  obtain ⟨_, C, _, rfl⟩ := hA
  exact mem_powerset.mpr inter_subset_right

private lemma restrictedSplits_props (U : UnrootedBinaryTree S) {A : Finset S}
    (hA : A ∈ restrictedSplits M U) :
    A.Nonempty ∧ A ⊆ (M.leaves.image Prod.fst).erase M.anchor.1 := by
  simp only [restrictedSplits, mem_erase, mem_image] at hA
  obtain ⟨hne, C, hC, rfl⟩ := hA
  refine ⟨nonempty_iff_ne_empty.mpr hne, fun s hs => ?_⟩
  obtain ⟨hsC, hsL⟩ := mem_inter.mp hs
  refine mem_erase.mpr ⟨?_, hsL⟩
  rintro rfl
  exact notMem_of_mem_clusterSet U M.anchor.1 hC hsC

private lemma pendantSides_subset_restrictedSplits (U : UnrootedBinaryTree S) :
    pendantSides (M.leaves.image Prod.fst) M.anchor.1 ⊆ restrictedSplits M U := by
  intro A hA
  simp only [pendantSides, mem_erase, mem_insert, mem_image] at hA
  obtain ⟨hne, rfl | ⟨s, hs, rfl⟩⟩ := hA
  · have hU := isBinaryHierarchy_clusterSet U M.anchor.1
    simp only [restrictedSplits, mem_erase, mem_image]
    refine ⟨hne, univ.erase M.anchor.1, hU.1, ?_⟩
    ext x
    simp only [mem_inter, mem_erase, mem_univ, and_true]
  · obtain ⟨hsne, hsL⟩ := hs
    have hsL' : s ∈ M.leaves.image Prod.fst := mem_image.mpr hsL
    have hU := isBinaryHierarchy_clusterSet U M.anchor.1
    simp only [restrictedSplits, mem_erase, mem_image]
    refine ⟨singleton_ne_empty s, {s}, hU.2.2.1 s (mem_erase.mpr ⟨hsne, mem_univ s⟩), ?_⟩
    ext x
    simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact hsL'

private lemma liftSide_nontrivial_of_not_pendant (U : UnrootedBinaryTree S) {A : Finset S}
    (hA : A ∈ restrictedSplits M U)
    (hnp : A ∉ pendantSides (M.leaves.image Prod.fst) M.anchor.1) :
    2 ≤ (liftSide M A).card ∧ 2 ≤ (M.leaves \ liftSide M A).card := by
  obtain ⟨hAne, hAsub⟩ := restrictedSplits_props M U hA
  have hAL : A ⊆ M.leaves.image Prod.fst := hAsub.trans (erase_subset _ _)
  have hcard1 : 2 ≤ A.card := by
    by_contra hlt
    have h1 : A.card = 1 := by have := hAne.card_pos; omega
    obtain ⟨s, rfl⟩ := card_eq_one.mp h1
    have hs : s ∈ (M.leaves.image Prod.fst).erase M.anchor.1 := hAsub (mem_singleton_self s)
    obtain ⟨hsne, hsL⟩ := mem_erase.mp hs
    apply hnp
    simp only [pendantSides, mem_erase, mem_insert, mem_image]
    exact ⟨singleton_ne_empty s, Or.inr ⟨s, ⟨hsne, mem_image.mp hsL⟩, rfl⟩⟩
  have hcard2 : 2 ≤ ((M.leaves.image Prod.fst) \ A).card := by
    have hne_top : A ≠ (M.leaves.image Prod.fst).erase M.anchor.1 := by
      intro hEq
      apply hnp
      rw [hEq]
      simp only [pendantSides, mem_erase, mem_insert]
      exact ⟨hEq ▸ hAne.ne_empty, Or.inl trivial⟩
    obtain ⟨s, hsE, hns⟩ :=
      exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, hne_top⟩)
    obtain ⟨hsne, hsL⟩ := mem_erase.mp hsE
    have hpair : ({M.anchor.1, s} : Finset S) ⊆ (M.leaves.image Prod.fst) \ A := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_image_of_mem Prod.fst M.valid.1,
          fun hm => (mem_erase.mp (hAsub hm)).1 rfl⟩
      · exact mem_sdiff.mpr ⟨hsL, hns⟩
    have hpc : ({M.anchor.1, s} : Finset S).card = 2 := card_pair hsne.symm
    exact hpc ▸ card_le_card hpair
  refine ⟨hcard1.trans ?_, hcard2.trans ?_⟩
  · calc A.card = ((liftSide M A).image Prod.fst).card := by rw [image_fst_liftSide M hAL]
      _ ≤ (liftSide M A).card := card_image_le
  · have hsub : (M.leaves.image Prod.fst) \ A ⊆ (M.leaves \ liftSide M A).image Prod.fst := by
      intro s hs
      obtain ⟨hsL, hns⟩ := mem_sdiff.mp hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hsL
      exact mem_image_of_mem Prod.fst (mem_sdiff.mpr ⟨hp, fun hm => hns (mem_filter.mp hm).2⟩)
    exact (card_le_card hsub).trans card_image_le

private lemma restrictedSplits_isBinaryHierarchy (U : UnrootedBinaryTree S)
    (hne : ((M.leaves.image Prod.fst).erase M.anchor.1).Nonempty) :
    IsBinaryHierarchy ((M.leaves.image Prod.fst).erase M.anchor.1) (restrictedSplits M U) := by
  set L' := (M.leaves.image Prod.fst).erase M.anchor.1
  set H := clusterSet U M.anchor.1
  have hH := isBinaryHierarchy_clusterSet U M.anchor.1
  have hR : restrictedSplits M U = (H.image (· ∩ L')).erase ∅ := by
    ext A
    simp only [restrictedSplits, mem_erase, mem_image, and_congr_right_iff]
    intro _
    apply exists_congr
    intro C
    apply and_congr_right
    intro hC
    have hEq : C ∩ M.leaves.image Prod.fst = C ∩ L' := by
      ext s
      simp only [L', mem_inter, mem_erase]
      constructor
      · rintro ⟨hsC, hsL⟩
        exact ⟨hsC, fun h => notMem_of_mem_clusterSet U M.anchor.1 hC (h ▸ hsC), hsL⟩
      · rintro ⟨hsC, _, hsL⟩
        exact ⟨hsC, hsL⟩
    rw [hEq]
  rw [hR]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_erase, mem_image]
    refine ⟨hne.ne_empty, univ.erase M.anchor.1, hH.1, ?_⟩
    exact inter_eq_right.mpr (erase_subset_erase _ (subset_univ _))
  · intro D hD
    simp only [mem_erase, mem_image] at hD
    obtain ⟨hDne, C, _, rfl⟩ := hD
    exact ⟨nonempty_iff_ne_empty.mpr hDne, inter_subset_right⟩
  · intro x hx
    simp only [mem_erase, mem_image]
    refine ⟨singleton_ne_empty x, {x},
      hH.2.2.1 x (mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩), ?_⟩
    exact inter_eq_left.mpr (singleton_subset_iff.mpr hx)
  · intro D₁ hD₁ D₂ hD₂
    simp only [mem_erase, mem_image] at hD₁ hD₂
    obtain ⟨_, C₁, hC₁, rfl⟩ := hD₁
    obtain ⟨_, C₂, hC₂, rfl⟩ := hD₂
    rcases hH.2.2.2.1 C₁ hC₁ C₂ hC₂ with h | h | h
    · exact Or.inl (inter_subset_inter_right h)
    · exact Or.inr (Or.inl (inter_subset_inter_right h))
    · exact Or.inr (Or.inr (h.mono inter_subset_left inter_subset_left))
  · intro D hD hDcard
    have hex : ∃ n, ∃ C ∈ H, C ∩ L' = D ∧ C.card = n := by
      simp only [mem_erase, mem_image] at hD
      obtain ⟨_, C, hC, hCD⟩ := hD
      exact ⟨C.card, C, hC, hCD, rfl⟩
    let m := Nat.find hex
    obtain ⟨C, hC, hCD, hCm⟩ := Nat.find_spec hex
    have hCcard : 1 < C.card := lt_of_lt_of_le hDcard (hCD ▸ card_le_card inter_subset_left)
    obtain ⟨C₁, hC₁, C₂, hC₂, hdisj, hunion⟩ := hH.2.2.2.2 C hC hCcard
    have hC₁lt : C₁.card < C.card := by
      have hpos : 0 < C₂.card := (hH.2.1 C₂ hC₂).1.card_pos
      have : C.card = C₁.card + C₂.card := by rw [← hunion, card_union_of_disjoint hdisj]
      omega
    have hC₂lt : C₂.card < C.card := by
      have hpos : 0 < C₁.card := (hH.2.1 C₁ hC₁).1.card_pos
      have : C.card = C₁.card + C₂.card := by rw [← hunion, card_union_of_disjoint hdisj]
      omega
    have hUD : (C₁ ∩ L') ∪ (C₂ ∩ L') = D := by
      rw [← union_inter_distrib_right, hunion, hCD]
    have hne₁ : C₁ ∩ L' ≠ ∅ := by
      intro hempty
      rw [hempty, empty_union] at hUD
      exact Nat.find_min hex (hCm ▸ hC₂lt) ⟨C₂, hC₂, hUD, rfl⟩
    have hne₂ : C₂ ∩ L' ≠ ∅ := by
      intro hempty
      rw [hempty, union_empty] at hUD
      exact Nat.find_min hex (hCm ▸ hC₁lt) ⟨C₁, hC₁, hUD, rfl⟩
    refine ⟨C₁ ∩ L', ?_, C₂ ∩ L', ?_, hdisj.mono inter_subset_left inter_subset_left, hUD⟩
    · exact mem_erase.mpr ⟨hne₁, mem_image_of_mem _ hC₁⟩
    · exact mem_erase.mpr ⟨hne₂, mem_image_of_mem _ hC₂⟩

private lemma restrictedSplits_card_eq (U₁ U₂ : UnrootedBinaryTree S) :
    (restrictedSplits M U₁).card = (restrictedSplits M U₂).card := by
  by_cases hne : ((M.leaves.image Prod.fst).erase M.anchor.1).Nonempty
  · have h1 := IsBinaryHierarchy.card_add_one (restrictedSplits_isBinaryHierarchy M U₁ hne)
    have h2 := IsBinaryHierarchy.card_add_one (restrictedSplits_isBinaryHierarchy M U₂ hne)
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    have empty_of : ∀ U, restrictedSplits M U = ∅ := fun U =>
      eq_empty_iff_forall_notMem.mpr fun A hA => by
        obtain ⟨hAne, hsub⟩ := restrictedSplits_props M U hA
        rw [hne] at hsub
        exact hAne.ne_empty (subset_empty.mp hsub)
    rw [empty_of U₁, empty_of U₂]

private lemma expand_card_eq (U₁ U₂ : UnrootedBinaryTree S) :
    (expand M (clusterSet U₁ M.anchor.1)).card = (expand M (clusterSet U₂ M.anchor.1)).card := by
  let P := pendantSides (M.leaves.image Prod.fst) M.anchor.1
  let nP := P.filter fun A => 2 ≤ (liftSide M A).card ∧ 2 ≤ (M.leaves \ liftSide M A).card
  have hcard : ∀ U, (expand M (clusterSet U M.anchor.1)).card + P.card =
      (restrictedSplits M U).card + nP.card := by
    intro U
    let R := restrictedSplits M U
    have hPR : P ⊆ R := pendantSides_subset_restrictedSplits M U
    have hEq : expand M (clusterSet U M.anchor.1) = ((R \ P) ∪ nP).image (liftSide M) := by
      rw [expand_eq_image_liftSide M U]
      ext B
      simp only [mem_filter, mem_image, mem_union, mem_sdiff, nP]
      constructor
      · rintro ⟨⟨A, hAR, rfl⟩, hnt⟩
        by_cases hAP : A ∈ P
        · exact ⟨A, Or.inr ⟨hAP, hnt⟩, rfl⟩
        · exact ⟨A, Or.inl ⟨hAR, hAP⟩, rfl⟩
      · rintro ⟨A, ⟨hAR, hAP⟩ | ⟨hAP, hnt⟩, rfl⟩
        · exact ⟨⟨A, hAR, rfl⟩, liftSide_nontrivial_of_not_pendant M U hAR hAP⟩
        · exact ⟨⟨A, hPR hAP, rfl⟩, hnt⟩
    have hsub : ((R \ P) ∪ nP : Finset (Finset S)) ⊆ (M.leaves.image Prod.fst).powerset := by
      intro A hA
      rcases mem_union.mp hA with h | h
      · exact restrictedSplits_subset_powerset M U (mem_sdiff.mp h).1
      · exact restrictedSplits_subset_powerset M U (hPR (mem_filter.mp h).1)
    have hdisj : Disjoint (R \ P) nP :=
      disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_filter.mp h2).1
    have hinj : Set.InjOn (liftSide M) ((R \ P) ∪ nP : Finset (Finset S)) :=
      (liftSide_injOn M).mono fun A hA => mem_powerset.mp (hsub hA)
    rw [hEq, card_image_of_injOn hinj, card_union_of_disjoint hdisj]
    have hPRcard := card_sdiff_add_card_eq_card hPR
    change (R \ P).card + P.card = R.card at hPRcard
    change (R \ P).card + nP.card + P.card = R.card + nP.card
    omega
  have h1 := hcard U₁
  have h2 := hcard U₂
  have hR := restrictedSplits_card_eq M U₁ U₂
  omega

private lemma splits_inter_expand_card_eq (U : UnrootedBinaryTree S) :
    (M.splits ∩ expand M (clusterSet U M.anchor.1)).card =
      ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U).card := by
  have hEq : M.splits ∩ expand M (clusterSet U M.anchor.1) =
      (collapse M).splits.filter fun B => B.image Prod.fst ∈ restrictedSplits M U := by
    ext B
    simp only [mem_inter, mem_filter, collapse, separating]
    constructor
    · rintro ⟨hBM, hBE⟩
      rw [expand_eq_image_liftSide M U] at hBE
      obtain ⟨himg, _⟩ := mem_filter.mp hBE
      obtain ⟨A, hAR, rfl⟩ := mem_image.mp himg
      have hAL : A ⊆ M.leaves.image Prod.fst :=
        mem_powerset.mp (restrictedSplits_subset_powerset M U hAR)
      exact ⟨⟨hBM, liftSide_mem_separating_iff M hAL⟩, (image_fst_liftSide M hAL).symm ▸ hAR⟩
    · rintro ⟨⟨hBM, hsep⟩, hAR⟩
      refine ⟨hBM, ?_⟩
      rw [expand_eq_image_liftSide M U]
      have hBL : B ⊆ M.leaves := (M.valid.2.1 B hBM).1
      have hsz := (M.valid.2.1 B hBM).2.2
      refine mem_filter.mpr ⟨mem_image.mpr ⟨B.image Prod.fst, hAR,
        (eq_liftSide_of_mem_separating M hBL hsep).symm⟩, hsz⟩
  have hEq2 : (collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U =
      ((collapse M).splits.filter fun B => B.image Prod.fst ∈ restrictedSplits M U).image
        (·.image Prod.fst) := by
    ext A
    simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hAR⟩; exact ⟨B, ⟨hB, hAR⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hAR⟩, rfl⟩; exact ⟨⟨B, hB, rfl⟩, hAR⟩
  have hinj : Set.InjOn (fun B : Finset (S × X) => B.image Prod.fst)
      ↑((collapse M).splits.filter fun B => B.image Prod.fst ∈ restrictedSplits M U) := by
    intro B₁ hB₁ B₂ hB₂ hEqImg
    have h1 := mem_filter.mp (mem_filter.mp hB₁).1
    have h2 := mem_filter.mp (mem_filter.mp hB₂).1
    rw [eq_liftSide_of_mem_separating M (M.valid.2.1 B₁ h1.1).1 h1.2,
      eq_liftSide_of_mem_separating M (M.valid.2.1 B₂ h2.1).1 h2.2]
    exact congrArg (liftSide M) hEqImg
  rw [hEq, hEq2, card_image_of_injOn hinj]

private lemma card_inter_union_of_subset {α : Type*} [DecidableEq α]
    {I P R : Finset α} (hPR : P ⊆ R) :
    ((I ∪ P) ∩ R).card = (I ∩ R).card + (P \ I).card := by
  have hEq : (I ∪ P) ∩ R = (I ∩ R) ∪ (P \ I) := by
    ext x
    simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hxI | hxP, hxR⟩
      · exact Or.inl ⟨hxI, hxR⟩
      · by_cases h : x ∈ I
        · exact Or.inl ⟨h, hxR⟩
        · exact Or.inr ⟨hxP, h⟩
    · rintro (⟨hxI, hxR⟩ | ⟨hxP, _⟩)
      · exact ⟨Or.inl hxI, hxR⟩
      · exact ⟨Or.inr hxP, hPR hxP⟩
  have hdisj : Disjoint (I ∩ R) (P \ I) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  rw [hEq, card_union_of_disjoint hdisj]

private lemma induced_pendants_subset_pendantSides :
    (separating M (pendantSides M.leaves M.anchor)).image (·.image Prod.fst) ⊆
      pendantSides (M.leaves.image Prod.fst) M.anchor.1 := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  obtain ⟨hBp, hsep⟩ := mem_filter.mp hB
  simp only [pendantSides, mem_erase, mem_insert, mem_image] at hBp ⊢
  obtain ⟨hBne, rfl | ⟨p, hp, rfl⟩⟩ := hBp
  · refine ⟨(image_nonempty.mpr (nonempty_iff_ne_empty.mpr hBne)).ne_empty, Or.inl ?_⟩
    ext s
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨q, ⟨hqne, hqL⟩, rfl⟩
      refine ⟨?_, q, hqL, rfl⟩
      intro hEq
      have ha : M.anchor ∈ M.leaves \ M.leaves.erase M.anchor :=
        mem_sdiff.mpr ⟨M.valid.1, notMem_erase _ _⟩
      exact disjoint_left.mp hsep (mem_image_of_mem Prod.fst (mem_erase.mpr ⟨hqne, hqL⟩))
        (hEq ▸ mem_image_of_mem Prod.fst ha)
    · rintro ⟨hsne, q, hqL, rfl⟩
      exact ⟨q, ⟨fun h => hsne (congrArg Prod.fst h), hqL⟩, rfl⟩
  · obtain ⟨hpne, hpL⟩ := hp
    have hfst_ne : p.1 ≠ M.anchor.1 := by
      intro hEq
      have ha : M.anchor ∈ M.leaves \ {p} :=
        mem_sdiff.mpr ⟨M.valid.1, fun h => hpne (mem_singleton.mp h).symm⟩
      exact disjoint_left.mp hsep (by simp) (hEq ▸ mem_image_of_mem Prod.fst ha)
    exact ⟨by simp, Or.inr ⟨p.1, ⟨hfst_ne, ⟨p, hpL, rfl⟩⟩, by simp⟩⟩

private lemma editDistance_add_two_mul_shared_eq (U₁ U₂ : UnrootedBinaryTree S) :
    editDistance M U₁ +
        2 * ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U₁).card =
      editDistance M U₂ +
        2 * ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U₂).card := by
  have h1 : editDistance M U₁ = (M.splits ∆ expand M (clusterSet U₁ M.anchor.1)).card :=
    editGraph_dist_eq_card_symmDiff M.valid (expand_valid M U₁)
  have h2 : editDistance M U₂ = (M.splits ∆ expand M (clusterSet U₂ M.anchor.1)).card :=
    editGraph_dist_eq_card_symmDiff M.valid (expand_valid M U₂)
  have hc1 := card_symmDiff_add_two_mul_inter M.splits (expand M (clusterSet U₁ M.anchor.1))
  have hc2 := card_symmDiff_add_two_mul_inter M.splits (expand M (clusterSet U₂ M.anchor.1))
  rw [← h1, splits_inter_expand_card_eq M U₁] at hc1
  rw [← h2, splits_inter_expand_card_eq M U₂] at hc2
  have he := expand_card_eq M U₁ U₂
  omega

private lemma reducedRF_add_two_mul_shared_eq (U₁ U₂ : UnrootedBinaryTree S) :
    reducedRF M U₁ +
        2 * ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U₁).card =
      reducedRF M U₂ +
        2 * ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U₂).card := by
  have hsym1 := card_symmDiff_add_two_mul_inter (restrictedSplits M U₁) (reducedSplits M)
  have hsym2 := card_symmDiff_add_two_mul_inter (restrictedSplits M U₂) (reducedSplits M)
  rw [inter_comm (restrictedSplits M U₁)] at hsym1
  rw [inter_comm (restrictedSplits M U₂)] at hsym2
  change reducedRF M U₁ + 2 * (reducedSplits M ∩ restrictedSplits M U₁).card = _ at hsym1
  change reducedRF M U₂ + 2 * (reducedSplits M ∩ restrictedSplits M U₂).card = _ at hsym2
  rw [reducedSplits,
    card_inter_union_of_subset (pendantSides_subset_restrictedSplits M U₁)] at hsym1
  rw [reducedSplits,
    card_inter_union_of_subset (pendantSides_subset_restrictedSplits M U₂)] at hsym2
  have hR := restrictedSplits_card_eq M U₁ U₂
  omega

private lemma card_inter_inducedSplits_eq (U : UnrootedBinaryTree S) :
    (restrictedSplits M U ∩ inducedSplits M).card =
      ((collapse M).splits.image (·.image Prod.fst) ∩ restrictedSplits M U).card +
        ((separating M (pendantSides M.leaves M.anchor)).image (·.image Prod.fst) \
          (collapse M).splits.image (·.image Prod.fst)).card := by
  have hEq : inducedSplits M =
      (collapse M).splits.image (·.image Prod.fst) ∪
        (separating M (pendantSides M.leaves M.anchor)).image (·.image Prod.fst) := by
    simp only [inducedSplits, collapse, separating, filter_union, image_union]
  rw [inter_comm, hEq]
  exact card_inter_union_of_subset
    ((induced_pendants_subset_pendantSides M).trans (pendantSides_subset_restrictedSplits M U))

end TreeLift

/-! ### Main equivalence theorem -/

/-- Let `P` be a finite profile of unrooted trees, possibly unresolved, whose leaves are
pairs of a species in a finite set `S` and a copy index in a finite set `X`. Each tree uses
its own nonempty subset of these pairs. Trees are considered up to suppression of degree-two
vertices. Repeated inputs count with multiplicity. A candidate `T` is an unrooted binary tree
with leaves labelled bijectively by `S`.

For each input `M`, restrict `T` to the species present in `M` and extend it by attaching
each species' copies as a star at its leaf. Count the fewest internal edge contractions and
inverse refinements from `M` to this extension. Then `T` minimises the sum of these distances
if and only if it minimises the sum of ordinary Robinson–Foulds distances to the reduced
inputs. To reduce `M`, contract each internal edge with a species on both sides and retain
one leaf per species. Ordinary distance counts the bipartitions in the symmetric difference
between the restricted candidate and the reduced tree.

Equivalently, `T` maximises the sum, over `M`, of the numbers of bipartitions shared by the
restricted candidate and `M` itself. An edge of `M` induces a bipartition exactly when its sides
have disjoint species sets. Pendant edges count too; each bipartition counts once. All three
optimisations range over the same binary candidates, and a one-species restriction has no
bipartitions.

Source: [E. K. Molloy and T. Warnow, *FastMulRFS: fast and accurate species tree estimation
under generic gene duplication and loss models* (§§2.2–2.4, Definition 1, Theorem 2 and
appendix Lemma 13) (not read; unverified)][molloy2020fastmulrfs]. -/
theorem optimalMulRF_iff_reducedRF_iff_maximumSupport
    {ι S X : Type} [Fintype ι] [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    (P : ι → InputTree (S × X)) (T : UnrootedBinaryTree S) :
    let original := fun U => ∑ i, editDistance (P i) U
    let reduced := fun U => ∑ i, reducedRF (P i) U
    let support := fun U => ∑ i, (restrictedSplits (P i) U ∩ inducedSplits (P i)).card
    (IsMinOn original Set.univ T ↔ IsMinOn reduced Set.univ T) ∧
      (IsMinOn original Set.univ T ↔ IsMaxOn support Set.univ T) := by
  let shared (U : UnrootedBinaryTree S) :=
    ∑ i, ((collapse (P i)).splits.image (·.image Prod.fst) ∩ restrictedSplits (P i) U).card
  have h1 : ∀ U, (∑ i, editDistance (P i) T) + 2 * shared T =
      (∑ i, editDistance (P i) U) + 2 * shared U := fun U => by
    have h := sum_congr (s₁ := (univ : Finset ι)) rfl
      fun i _ => editDistance_add_two_mul_shared_eq (P i) T U
    simpa only [sum_add_distrib, ← mul_sum, shared] using h
  have h2 : ∀ U, (∑ i, reducedRF (P i) T) + 2 * shared T =
      (∑ i, reducedRF (P i) U) + 2 * shared U := fun U => by
    have h := sum_congr (s₁ := (univ : Finset ι)) rfl
      fun i _ => reducedRF_add_two_mul_shared_eq (P i) T U
    simpa only [sum_add_distrib, ← mul_sum, shared] using h
  have h3 : ∀ U, ∑ i, (restrictedSplits (P i) U ∩ inducedSplits (P i)).card =
      shared U + ∑ i, ((separating (P i) (pendantSides (P i).leaves (P i).anchor)).image
        (·.image Prod.fst) \ (collapse (P i)).splits.image (·.image Prod.fst)).card := fun U => by
    have h := sum_congr (s₁ := (univ : Finset ι)) rfl
      fun i _ => card_inter_inducedSplits_eq (P i) U
    simpa only [sum_add_distrib, shared] using h
  constructor
  · simp only [isMinOn_iff, Set.mem_univ, true_implies]
    refine forall_congr' fun U => ?_
    have e1 := h1 U
    have e2 := h2 U
    omega
  · simp only [isMinOn_iff, isMaxOn_iff, Set.mem_univ, true_implies]
    refine forall_congr' fun U => ?_
    have e1 := h1 U
    have e3T := h3 T
    have e3U := h3 U
    omega

end Phylogenetics.MulRF
