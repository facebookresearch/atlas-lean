/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AgreementForestMetric
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import MathlibExt.Combinatorics.Finpartition.MultiMerge

/-!
# Tree bisection and reconnection via agreement forests

Here `tbrDist_eq_mafNumber` identifies the TBR distance with the minimum number of parts
of an agreement forest minus one. `AgreementForestMetric` proves `mafNumber_isMetric`;
`TBRDistanceShared` defines the distance using a common edge split and agreement of
quartets within each side. `IsAgreementForest` in `TBRDistanceDefs` requires the spans
of distinct parts to be vertex-disjoint in each tree.

## References

* [B. L. Allen and M. Steel, *Subtree transfer operations and their induced metrics on
  evolutionary trees* (Theorem 2.13)][allenSteel2001subtree] (not read; unverified).
-/

public section

namespace WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {T U W : UnrootedBinaryTree X} {A B C D L S R : Finset X}
variable {P : Finpartition (univ : Finset X)}

/-- Two nonempty sets of taxa in an unrooted binary tree span disjoint subtrees if and only
if some edge has all of the first set on one side and all of the second on the other. -/
theorem disjoint_spanVerts_iff_exists_split (ha : A.Nonempty) (hb : B.Nonempty) :
    Disjoint (spanVerts T A) (spanVerts T B) ↔ ∃ C ∈ edgeSplits T, A ⊆ C ∧ B ⊆ Cᶜ := by
  constructor
  · intro h
    obtain ⟨b, hB⟩ := hb
    obtain ⟨v, hv⟩ := nearest_exists T b A
    obtain ⟨hva, hmin⟩ := hv ha
    exact separating_split b hva hmin (leaf_mem T hB) (by simp) (Set.disjoint_left.mp h hva)
  · rintro ⟨C, hC, hac, hbc⟩
    obtain ⟨⟨p, v⟩, he, rfl⟩ := Finset.mem_image.mp hC
    have hpv : T.G.Adj p v := (Finset.mem_filter.mp he).2
    rw [compl_edgeSide T hpv] at hbc
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (span_side hpv hac hx).asymm (span_side hpv.symm hbc hy)

private def Apart (T : UnrootedBinaryTree X) (A B : Finset X) : Prop :=
  ∃ S ∈ edgeSplits T, A ⊆ S ∧ B ⊆ Sᶜ

private theorem Apart.symm (h : Apart T A B) : Apart T B A := by
  obtain ⟨S, hs, ha, hb⟩ := h
  exact ⟨_, compl_mem_edgeSplits hs, hb, by simpa⟩

private theorem Apart.disjoint (h : Apart T A B) : Disjoint A B := by
  obtain ⟨S, _, ha, hb⟩ := h
  exact (subset_compl_iff_disjoint_left.mp hb).mono_left ha

private theorem reverse_agreement (h : RestrictionsAgree T U L) : RestrictionsAgree U T L :=
  fun a ha b hb c hc d hd hn => (h a ha b hb c hc d hd hn).symm

private theorem Apart.transfer (h : Apart T A B) (hl : RestrictionsAgree T U L)
    (ha : A.Nonempty) (hb : B.Nonempty) (hal : A ⊆ L) (hbl : B ⊆ L) : Apart U A B :=
  (disjoint_spanVerts_iff_exists_split ha hb).mp (transfer_disjoint hl hal hbl
    ((disjoint_spanVerts_iff_exists_split ha hb).mpr h))

private theorem split_nonempty (x : X) (hs : S ∈ edgeSplits T) : S.Nonempty := by
  rw [← splitSet_eq_edgeSplits T x] at hs
  rcases mem_union.mp hs with h | h
  · exact ((isBinaryHierarchy_clusterSet T x).2.1 S h).1
  · obtain ⟨C, hC, rfl⟩ := mem_image.mp h
    exact ⟨x, mem_compl.mpr (notMem_of_mem_clusterSet T x hC)⟩

private theorem leaf_split (T : UnrootedBinaryTree X) {a b : X} (h : a ≠ b) :
    {a} ∈ edgeSplits T :=
  mem_edgeSplits_of_mem_clusterSet ((isBinaryHierarchy_clusterSet T b).2.2.1 a
    (mem_erase.mpr ⟨h, mem_univ _⟩))

/-! ### How to check a restriction

It suffices to carry each separation forward: a binary tree already resolves every
quartet, so the new tree cannot display an extra resolution.
-/

private theorem agree_of_apart
    (lift : ∀ {C D : Finset X}, C.Nonempty → D.Nonempty → C ⊆ L → D ⊆ L →
      Apart T C D → Apart U C D) : RestrictionsAgree T U L := by
  intro a ha b hb c hc d hd hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  let q : Finset X := {a, b, c, d}
  have hq : q ∈ quartets := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    simp [q, hab, hac, had, hbc, hbd, hcd]
  have hql : q ⊆ L := by simp [q, insert_subset_iff, ha, hb, hc, hd]
  have hp : ({{a, b}, {c, d}} : Finset (Finset X)) ∈ resolutions q := by
    refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨by simp [q], card_pair hab⟩, ?_⟩
    have he : q \ {a, b} = {c, d} := by
      ext x
      simp only [q, mem_sdiff, mem_insert, mem_singleton]
      grind
    rw [he]
  obtain ⟨ρ, hρ, old⟩ := exists_induces T hq
  have new : Induces U q ρ := by
    obtain ⟨E, hE, he⟩ := old
    have hcard : (q ∩ E).card = 2 := by
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hρ
      obtain ⟨hf, hf'⟩ := mem_powersetCard.mp hF
      rcases mem_insert.mp he with e | e
      · exact e.symm ▸ hf'
      · rw [mem_singleton] at e
        rw [e, card_sdiff_of_subset hf, hf', (mem_powersetCard.mp hq).2]
    have hrest : (q \ E).Nonempty := by
      rw [← card_pos, card_sdiff, inter_comm E, hcard, (mem_powersetCard.mp hq).2]
      decide
    have sep : Apart T (q ∩ E) (q \ E) :=
      ⟨E, hE, inter_subset_right, fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩
    obtain ⟨F, hF, hleft, hright⟩ := lift (card_pos.mp (by omega)) hrest
      (inter_subset_left.trans hql) (sdiff_subset.trans hql) sep
    have hsame : q ∩ F = q ∩ E := by
      apply Subset.antisymm _ (subset_inter inter_subset_left hleft)
      intro x hx
      obtain ⟨hxq, hxf⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hxq, by_contra fun hxe =>
        mem_compl.mp (hright (mem_sdiff.mpr ⟨hxq, hxe⟩)) hxf⟩
    exact ⟨F, hF, hsame.symm ▸ he⟩
  rw [displaysQuartet_iff_induces T hac had hbc hbd,
    displaysQuartet_iff_induces U hac had hbc hbd]
  constructor
  · intro h
    rw [induces_unique T hq hp hρ h old]
    exact new
  · intro h
    rw [induces_unique U hq hp hρ h new]
    exact old

/-! ### Splits that do not cut a part -/

private def Clean (P : Finpartition (univ : Finset X)) (S : Finset X) : Prop :=
  ∀ C ∈ P.parts, C ⊆ S ∨ C ⊆ Sᶜ

-- Enlarge the side containing A as far as possible while avoiding B. If it cut C,
-- a side containing C and avoiding B would strictly enlarge it by compatibility.
private theorem clean_cut
    (sep : ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → Apart T C D)
    (ha : A ∈ P.parts) (hb : B ∈ P.parts) (hne : A ≠ B) :
    ∃ S ∈ edgeSplits T, Clean P S ∧ A ⊆ S ∧ B ⊆ Sᶜ := by
  obtain ⟨E, he, hae, hbe⟩ := sep A ha B hb hne
  obtain ⟨S, hs, hmax⟩ := ((edgeSplits T).filter fun S => A ⊆ S ∧ B ⊆ Sᶜ).exists_max_image
    card ⟨E, mem_filter.mpr ⟨he, hae, hbe⟩⟩
  obtain ⟨hS, has, hbs⟩ := mem_filter.mp hs
  refine ⟨S, hS, ?_, has, hbs⟩
  intro C hc
  by_cases h : C = B
  · exact Or.inr (h ▸ hbs)
  obtain ⟨D, hd, hcd, hbd⟩ := sep C hc B hb h
  obtain ⟨b, hB⟩ := P.nonempty_of_mem_parts hb
  rcases (compatible_iff_nested_or_disjoint (mem_compl.mp (hbs hB))
    (mem_compl.mp (hbd hB))).mp (compatible_of_mem_edgeSplits hS hd) with h | h | h
  · have heq := eq_of_subset_of_card_le h (hmax D (mem_filter.mpr ⟨hd, has.trans h, hbd⟩))
    exact Or.inl (heq.symm ▸ hcd)
  · exact Or.inl (hcd.trans h)
  · exact Or.inr (hcd.trans (subset_compl_iff_disjoint_left.mpr h))

-- Minimise the number of clean edges separating two parts. A third part that could
-- not be separated from their union would lie strictly between them.
private theorem neighbours
    (sep : ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → Apart T C D)
    (hp : 1 < P.parts.card) :
    ∃ A ∈ P.parts, ∃ B ∈ P.parts, A ≠ B ∧
      ∀ C ∈ P.parts, C ≠ A → C ≠ B → Apart T (A ∪ B) C := by
  classical
  let cuts (A B : Finset X) := (edgeSplits T).filter fun S => Clean P S ∧ A ⊆ S ∧ B ⊆ Sᶜ
  obtain ⟨E, he, F, hf, hef⟩ := one_lt_card.mp hp
  obtain ⟨⟨A, B⟩, hab, hmin⟩ := P.parts.offDiag.exists_min_image
    (fun p => (cuts p.1 p.2).card) ⟨(E, F), mem_offDiag.mpr ⟨he, hf, hef⟩⟩
  obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
  refine ⟨A, ha, B, hb, hne, ?_⟩
  intro C hc hca hcb
  by_contra hn
  have sub : cuts A C ⊆ cuts A B := by
    intro S hs
    obtain ⟨he, hcl, has, hcs⟩ := mem_filter.mp hs
    rcases hcl B hb with hbs | hbs
    · exact (hn ⟨S, he, union_subset has hbs, hcs⟩).elim
    · exact mem_filter.mpr ⟨he, hcl, has, hbs⟩
  obtain ⟨S, hs, hcl, hcs, hbs⟩ := clean_cut sep hc hb hcb
  have has : A ⊆ S := (hcl A ha).resolve_right fun h => hn
    ⟨_, compl_mem_edgeSplits hs, union_subset h hbs, by simpa⟩
  have hlt : (cuts A C).card < (cuts A B).card := by
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨S, mem_filter.mpr ⟨hs, hcl, has, hbs⟩, ?_⟩)
    obtain ⟨c, hC⟩ := P.nonempty_of_mem_parts hc
    exact fun h => mem_compl.mp ((mem_filter.mp h).2.2.2 hC) (hcs hC)
  exact hlt.not_ge (hmin (A, C) (mem_offDiag.mpr ⟨ha, hc, hca.symm⟩))

/-! ### Reconnecting two sides -/

private def Branch (R D : Finset X) : Prop := D ⊆ R ∨ D ⊆ Rᶜ

private theorem orient (hr : R ∈ edgeSplits T) (hd : D ∈ edgeSplits T) :
    Branch R D ∨ Branch R Dᶜ := by
  rcases compatible_of_mem_edgeSplits hd hr with h | h | h | h
  · exact .inl (.inr (subset_compl_iff_disjoint_right.mpr h))
  · exact .inl (.inl (disjoint_compl_right_iff.mp h))
  · exact .inr (.inr (subset_compl_iff_disjoint_right.mpr h))
  · exact .inr (.inl (disjoint_compl_right_iff.mp h))

private def ClusterOn (T : UnrootedBinaryTree X) (S R C : Finset X) : Prop :=
  C = S ∨ ∃ D ∈ edgeSplits T, Branch R D ∧ C = D ∩ S

private theorem ClusterOn.subset (h : ClusterOn T S R C) : C ⊆ S := by
  rcases h with rfl | ⟨_, _, _, rfl⟩
  · exact Subset.rfl
  · exact inter_subset_right

private theorem ClusterOn.compatible (hs : S.Nonempty) (hr : R ∈ edgeSplits T)
    (hc : ClusterOn T S R C) (hd : ClusterOn T S R D) : Compatible C D := by
  have sub {E F : Finset X} (h : E ⊆ F) : Compatible E F :=
    Or.inr (Or.inl (disjoint_compl_right_iff.mpr h))
  rcases hc with rfl | ⟨E, he, hE, rfl⟩
  · exact (sub hd.subset).symm
  rcases hd with rfl | ⟨F, hf, hF, rfl⟩
  · exact sub inter_subset_right
  obtain ⟨s, _⟩ := hs
  have same {L : Finset X} (hl : Lᶜ.Nonempty) (hel : E ⊆ L) (hfl : F ⊆ L) :
      Compatible (E ∩ S) (F ∩ S) := by
    obtain ⟨x, hx⟩ := hl
    rcases (compatible_iff_nested_or_disjoint (mt (@hel x) (mem_compl.mp hx))
      (mt (@hfl x) (mem_compl.mp hx))).mp (compatible_of_mem_edgeSplits he hf) with h | h | h
    · exact sub (inter_subset_inter h Subset.rfl)
    · exact (sub (inter_subset_inter h Subset.rfl)).symm
    · exact Or.inl (h.mono inter_subset_left inter_subset_left)
  rcases hE with hE | hE <;> rcases hF with hF | hF
  · exact same (split_nonempty s (compl_mem_edgeSplits hr)) hE hF
  · exact Or.inl ((subset_compl_iff_disjoint_left.mp hF).mono
      (inter_subset_left.trans hE) inter_subset_left)
  · exact Or.inl ((subset_compl_iff_disjoint_right.mp hE).mono
      inter_subset_left (inter_subset_left.trans hF))
  · exact same (by simpa using split_nonempty s hr) hE hF

private def Mounted (T W : UnrootedBinaryTree X) (S R : Finset X) : Prop :=
  ∀ ⦃C⦄, C.Nonempty → ClusterOn T S R C → C ∈ edgeSplits W

private theorem reconnect (hs : S.Nonempty) (ht : Sᶜ.Nonempty)
    (hr : R ∈ edgeSplits T) (hl : L ∈ edgeSplits T) :
    ∃ W, Mounted T W S R ∧ Mounted T W Sᶜ L := by
  classical
  let F := univ.filter fun C : Finset X => C.Nonempty ∧ (ClusterOn T S R C ∨ ClusterOn T Sᶜ L C)
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have hn : 1 < Fintype.card X := Fintype.one_lt_card_iff.mpr
    ⟨a, b, fun e => mem_compl.mp hb (e ▸ ha)⟩
  have proper : ∀ C ∈ F, C.Nonempty ∧ Cᶜ.Nonempty := by
    intro C hc
    obtain ⟨hnc, hc | hc⟩ := (mem_filter.mp hc).2
    · exact ⟨hnc, b, compl_subset_compl.mpr hc.subset hb⟩
    · exact ⟨hnc, a, subset_compl_comm.mp hc.subset ha⟩
  obtain ⟨W, hw⟩ := (splits_equivalence hn F proper).mpr (by
    intro C hc D hd
    rcases (mem_filter.mp hc).2.2 with h | h <;> rcases (mem_filter.mp hd).2.2 with g | g
    · exact h.compatible ⟨a, ha⟩ hr g
    · exact Or.inl ((subset_compl_iff_disjoint_left.mp g.subset).mono_left h.subset)
    · exact Or.inl ((subset_compl_iff_disjoint_right.mp h.subset).mono_right g.subset)
    · exact h.compatible ⟨b, hb⟩ hl g)
  exact ⟨W, fun _ ne h => hw (mem_filter.mpr ⟨mem_univ _, ne, .inl h⟩),
    fun _ ne h => hw (mem_filter.mpr ⟨mem_univ _, ne, .inr h⟩)⟩

private theorem Mounted.separate (hm : Mounted T W S R) (hc : C.Nonempty) (hcs : C ⊆ S)
    (he : D ∈ edgeSplits T) (hD : Branch R D) (hcd : C ⊆ D)
    (havoid : ∀ x ∈ B, x ∈ S → x ∉ D) : Apart W C B := by
  have hsub := subset_inter hcd hcs
  refine ⟨_, hm (hc.mono hsub) (.inr ⟨D, he, hD, rfl⟩), hsub, ?_⟩
  intro x hx
  exact mem_compl.mpr fun h => havoid x hx (mem_inter.mp h).2 (mem_inter.mp h).1

private theorem Mounted.agree (hm : Mounted T W S R) (hr : R ∈ edgeSplits T) :
    RestrictionsAgree T W S := by
  apply agree_of_apart
  rintro C D hc hd hcs hds ⟨E, he, hce, hde⟩
  rcases orient hr he with h | h
  · exact hm.separate hc hcs he h hce fun _ hx _ => mem_compl.mp (hde hx)
  · exact (hm.separate hd hds (compl_mem_edgeSplits he) h hde
      fun _ hx _ hn => mem_compl.mp hn (hce hx)).symm

/-! ### Choosing the attachment edge -/

private structure Anchor (T U : UnrootedBinaryTree X) (A : Finset X) (b : X) (R : Finset X) :
    Prop where
  split : R ∈ edgeSplits T
  away : ∀ E ∈ edgeSplits T, A ⊆ Eᶜ → Branch R E
  trace : ∀ D ∈ edgeSplits U, b ∉ D → (A ∩ D).Nonempty → ¬ A ⊆ D →
    ∃ E ∈ edgeSplits T, Branch R E ∧ A ∩ D ⊆ E ∧ A \ D ⊆ Eᶜ

-- If a separation is oriented towards the root, the root edge itself gives the
-- desired separation, since the other side of the root contains a taxon of A.
private theorem orient_trace (hne : (A ∩ D).Nonempty) (hr : R ∈ edgeSplits T)
    (h : Apart T (A ∩ D) (A \ D))
    (hside : A ∩ D ⊆ R) (hrest : (A ∩ Rᶜ).Nonempty) :
    ∃ E ∈ edgeSplits T, E ⊆ R ∧ A ∩ D ⊆ E ∧ A \ D ⊆ Eᶜ := by
  obtain ⟨E, he, hleft, hright⟩ := h
  obtain ⟨x, hx⟩ := hrest
  obtain ⟨ha, hx⟩ := mem_inter.mp hx
  have hxe : x ∉ E := mem_compl.mp (hright (mem_sdiff.mpr
    ⟨ha, fun hd => mem_compl.mp hx (hside (mem_inter.mpr ⟨ha, hd⟩))⟩))
  rcases (compatible_iff_nested_or_disjoint hxe (mem_compl.mp hx)).mp
    (compatible_of_mem_edgeSplits he hr) with h | h | h
  · exact ⟨E, he, h, hleft, hright⟩
  · exact ⟨R, hr, Subset.rfl, hside, hright.trans (compl_subset_compl.mpr h)⟩
  · obtain ⟨z, hz⟩ := hne
    exact (disjoint_left.mp h (hleft hz) (hside hz)).elim

private theorem choose_anchor (h : RestrictionsAgree T U A) (ha : A.Nonempty) {b : X}
    (hb : b ∉ A) : ∃ R, Anchor T U A b R := by
  obtain ⟨a, ha⟩ := ha
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  by_cases hsingle : A ⊆ {a}
  · refine ⟨{a}, leaf_split T hab, ?_, ?_⟩
    · intro E _ hE
      exact Or.inr (subset_compl_comm.mp (singleton_subset_iff.mpr (hE ha)))
    · rintro D _ _ ⟨x, hx⟩ hn
      obtain ⟨hxa, hxd⟩ := mem_inter.mp hx
      obtain rfl := mem_singleton.mp (hsingle hxa)
      exact (hn (hsingle.trans (singleton_subset_iff.mpr hxd))).elim
  let candidates := (edgeSplits U).filter fun D => a ∈ D ∧ b ∉ D ∧ ¬ A ⊆ D
  obtain ⟨F, hf, hmax⟩ := candidates.exists_max_image card
    ⟨{a}, mem_filter.mpr ⟨leaf_split U hab, mem_singleton_self _, by simp [hab.symm], hsingle⟩⟩
  obtain ⟨hF, haf, hbf, hnf⟩ := mem_filter.mp hf
  have pull (D : Finset X) (hd : D ∈ edgeSplits U) (hne : (A ∩ D).Nonempty) (hn : ¬ A ⊆ D) :
      Apart T (A ∩ D) (A \ D) := by
    have sep : Apart U (A ∩ D) (A \ D) :=
      ⟨D, hd, inter_subset_right, fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩
    obtain ⟨x, hx, hxd⟩ := not_subset.mp hn
    exact sep.transfer (reverse_agreement h) hne ⟨x, mem_sdiff.mpr ⟨hx, hxd⟩⟩
      inter_subset_left sdiff_subset
  obtain ⟨R, hr, hleft, hright⟩ := pull F hF ⟨a, mem_inter.mpr ⟨ha, haf⟩⟩ hnf
  obtain ⟨x, hx, hxf⟩ := not_subset.mp hnf
  have hxr := hright (mem_sdiff.mpr ⟨hx, hxf⟩)
  have har := hleft (mem_inter.mpr ⟨ha, haf⟩)
  refine ⟨R, hr, ?_, ?_⟩
  · intro E he hae
    refine (orient hr he).resolve_right ?_
    rintro (hsub | hsub)
    · exact mem_compl.mp hxr (hsub (hae hx))
    · exact mem_compl.mp (hsub (hae ha)) har
  · intro D hd hbd hne hn
    have hside : D ⊆ F ∨ Disjoint D F := by
      rcases (compatible_iff_nested_or_disjoint hbd hbf).mp
        (compatible_of_mem_edgeSplits hd hF) with hsub | hsub | hdis
      · exact .inl hsub
      · have heq := eq_of_subset_of_card_le hsub
          (hmax D (mem_filter.mpr ⟨hd, hsub haf, hbd, hn⟩))
        exact .inl heq.ge
      · exact .inr hdis
    rcases hside with hsub | hdis
    · obtain ⟨E, he, her, h₁, h₂⟩ := orient_trace hne hr (pull D hd hne hn)
        ((inter_subset_inter Subset.rfl hsub).trans hleft) ⟨x, mem_inter.mpr ⟨hx, hxr⟩⟩
      exact ⟨E, he, .inl her, h₁, h₂⟩
    · have hs : A ∩ D ⊆ Rᶜ := fun _ hy => hright (mem_sdiff.mpr
        ⟨(mem_inter.mp hy).1, disjoint_left.mp hdis (mem_inter.mp hy).2⟩)
      obtain ⟨E, he, her, h₁, h₂⟩ := orient_trace hne (compl_mem_edgeSplits hr)
        (pull D hd hne hn) hs ⟨a, mem_inter.mpr ⟨ha, by simpa⟩⟩
      exact ⟨E, he, .inr her, h₁, h₂⟩

-- A cluster avoiding the other block can be reproduced on this side alone.
private theorem Anchor.lift {b : X} (hr : Anchor T U A b R) (hm : Mounted T W S R)
    (ha : A ⊆ S) (hb : B ⊆ Sᶜ) {E : Finset X} (he : E ∈ edgeSplits U) (heb : b ∉ E)
    (hc : C.Nonempty) (hca : C ⊆ A) (hce : C ⊆ E) (hd : D ⊆ A ∪ B) (hde : D ⊆ Eᶜ) :
    Apart W C D := by
  have left : ∀ x ∈ D, x ∈ S → x ∈ A \ E := by
    intro x hx hxs
    exact mem_sdiff.mpr ⟨(mem_union.mp (hd hx)).resolve_right
      (fun hxb => mem_compl.mp (hb hxb) hxs), mem_compl.mp (hde hx)⟩
  by_cases h : A ⊆ E
  · refine ⟨S, hm (hc.mono (hca.trans ha)) (.inl rfl), hca.trans ha, ?_⟩
    intro x hx
    exact mem_compl.mpr fun hxs => mem_compl.mp (hde hx) (h (mem_sdiff.mp (left x hx hxs)).1)
  obtain ⟨F, hf, hor, h₁, h₂⟩ := hr.trace E he heb (hc.mono (subset_inter hca hce)) h
  exact hm.separate hc (hca.trans ha) hf hor ((subset_inter hca hce).trans h₁)
    fun x hx hxs => mem_compl.mp (h₂ (left x hx hxs))

private theorem agree_union {a b : X} (hax : a ∈ A) (hbx : b ∈ B)
    (h : Apart U A B) (ha : A ⊆ S) (hb : B ⊆ Sᶜ)
    (hr : Anchor T U A b R) (hl : Anchor T U B a L)
    (hm : Mounted T W S R) (hm' : Mounted T W Sᶜ L) : RestrictionsAgree U W (A ∪ B) := by
  obtain ⟨F, hf, haf, hbf⟩ := h
  have lift {C D E : Finset X} (hc : C.Nonempty) (hc' : C ⊆ A ∪ B) (hd' : D ⊆ A ∪ B)
      (he : E ∈ edgeSplits U) (hce : C ⊆ E) (hde : D ⊆ Eᶜ) (hor : Branch F E) :
      Apart W C D := by
    rcases hor with h | h
    · have hca : C ⊆ A := fun _ hx => (mem_union.mp (hc' hx)).resolve_right
        (fun hy => mem_compl.mp (hbf hy) (h (hce hx)))
      exact hr.lift hm ha hb he (fun hy => mem_compl.mp (hbf hbx) (h hy)) hc hca hce hd' hde
    · have hcb : C ⊆ B := fun _ hx => (mem_union.mp (hc' hx)).resolve_left
        (fun hy => mem_compl.mp (h (hce hx)) (haf hy))
      rw [union_comm] at hd'
      exact hl.lift hm' hb (by simpa using ha) he (fun hy => mem_compl.mp (h hy) (haf hax))
        hc hcb hce hd' hde
  apply agree_of_apart
  rintro C D hc hd hc' hd' ⟨E, he, hce, hde⟩
  rcases orient hf he with hor | hor
  · exact lift hc hc' hd' he hce hde hor
  · exact (lift hd hd' hc' (compl_mem_edgeSplits he) hde (by simpa) hor).symm

-- Attaching inside the span of A leaves an edge between any other part on
-- this side and the enlarged component.
private theorem Anchor.keep {b : X} (hr : Anchor T U A b R) (hm : Mounted T W S R)
    (hb : B ⊆ Sᶜ) (hc : C.Nonempty) (hcs : C ⊆ S) (h : Apart T C A) :
    Apart W C (A ∪ B) := by
  obtain ⟨D, hd, hcd, had⟩ := h
  apply hm.separate hc hcs hd (hr.away D hd had) hcd
  intro x hx hxs
  exact mem_compl.mp (had ((mem_union.mp hx).resolve_right fun hy => mem_compl.mp (hb hy) hxs))

/-! ### Merging two parts by one step -/

private theorem merge_step (hp : IsAgreementForest T U P) (hn : 1 < P.parts.card) :
    ∃ W, IsTBRStep T W ∧ ∃ Q, IsAgreementForest W U Q ∧ Q.parts.card + 1 = P.parts.card := by
  have src : ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → Apart T C D := fun _ hc _ hd h =>
    (disjoint_spanVerts_iff_exists_split (P.nonempty_of_mem_parts hc)
      (P.nonempty_of_mem_parts hd)).mp (hp.2 _ hc _ hd h).1
  have tgt : ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → Apart U C D := fun _ hc _ hd h =>
    (disjoint_spanVerts_iff_exists_split (P.nonempty_of_mem_parts hc)
      (P.nonempty_of_mem_parts hd)).mp (hp.2 _ hc _ hd h).2
  obtain ⟨A, ha, B, hb, hab, near⟩ := neighbours tgt hn
  obtain ⟨S, hs, clean, has, hbs⟩ := clean_cut src ha hb hab
  obtain ⟨a, hax⟩ := P.nonempty_of_mem_parts ha
  obtain ⟨b, hbx⟩ := P.nonempty_of_mem_parts hb
  have sep := tgt A ha B hb hab
  obtain ⟨R, hr⟩ := choose_anchor (hp.1 A ha) ⟨a, hax⟩ (disjoint_left.mp sep.disjoint.symm hbx)
  obtain ⟨L, hl⟩ := choose_anchor (hp.1 B hb) ⟨b, hbx⟩ (disjoint_left.mp sep.disjoint hax)
  obtain ⟨W, hm, hm'⟩ := reconnect ⟨a, has hax⟩ ⟨b, hbs hbx⟩ hr.split hl.split
  have left := hm.agree hr.split
  have right := hm'.agree hl.split
  have step : IsTBRStep T W := ⟨S, hs, hm ⟨a, has hax⟩ (.inl rfl), left, right⟩
  have hK : ({A, B} : Finset (Finset X)) ⊆ P.parts := by simp [insert_subset_iff, ha, hb]
  have hne : ({A, B} : Finset (Finset X)).Nonempty := ⟨A, by simp⟩
  let Q := P.mergeParts {A, B} hK hne
  have casesQ {C} (hc : C ∈ Q.parts) : C = A ∪ B ∨ C ∈ P.parts ∧ C ≠ A ∧ C ≠ B := by
    simpa [Q, Finpartition.mergeParts, sup_insert, sup_singleton, not_or] using hc
  refine ⟨W, step, Q, ⟨?_, ?_⟩, ?_⟩
  · intro C hc
    rcases casesQ hc with rfl | ⟨hc, _, _⟩
    · exact reverse_agreement (agree_union hax hbx sep has hbs hr hl hm hm')
    intro w hw x hx y hy z hz nd
    have ag : RestrictionsAgree T W C := by
      rcases clean C hc with h | h
      · exact fun w hw x hx y hy z hz => left w (h hw) x (h hx) y (h hy) z (h hz)
      · exact fun w hw x hx y hy z hz => right w (h hw) x (h hx) y (h hy) z (h hz)
    exact (ag w hw x hx y hy z hz nd).symm.trans (hp.1 C hc w hw x hx y hy z hz nd)
  · have merged {C} (hc : C ∈ P.parts) (hca : C ≠ A) (hcb : C ≠ B) :
        Apart W C (A ∪ B) ∧ Apart U C (A ∪ B) := by
      refine ⟨?_, (near C hc hca hcb).symm⟩
      rcases clean C hc with h | h
      · exact hr.keep hm hbs (P.nonempty_of_mem_parts hc) h (src C hc A ha hca)
      · rw [union_comm]
        exact hl.keep hm' (by simpa using has) (P.nonempty_of_mem_parts hc) h (src C hc B hb hcb)
    intro C hc D hd hcd
    rw [disjoint_spanVerts_iff_exists_split (Q.nonempty_of_mem_parts hc)
      (Q.nonempty_of_mem_parts hd), disjoint_spanVerts_iff_exists_split
      (Q.nonempty_of_mem_parts hc) (Q.nonempty_of_mem_parts hd)]
    rcases casesQ hc with e | ⟨hc, hca, hcb⟩ <;> rcases casesQ hd with f | ⟨hd, hda, hdb⟩
    · exact (hcd (e.trans f.symm)).elim
    · rw [e]
      exact ⟨(merged hd hda hdb).1.symm, (merged hd hda hdb).2.symm⟩
    · rw [f]
      exact merged hc hca hcb
    · refine ⟨?_, tgt C hc D hd hcd⟩
      have hc' := P.nonempty_of_mem_parts hc
      have hd' := P.nonempty_of_mem_parts hd
      have h := src C hc D hd hcd
      have edge := hm ⟨a, has hax⟩ (.inl rfl)
      rcases clean C hc with hC | hC <;> rcases clean D hd with hD | hD
      · exact h.transfer left hc' hd' hC hD
      · exact ⟨S, edge, hC, hD⟩
      · exact Apart.symm ⟨S, edge, hD, hC⟩
      · exact h.transfer right hc' hd' hC hD
  · have eq := Finpartition.card_mergeParts hK hne (by rw [card_pair hab])
    rw [card_pair hab] at eq
    change Q.parts.card + 2 = _ at eq
    omega

/-! ### The two bounds -/

/-- An agreement forest of two unrooted binary trees with `k + 1` parts gives a sequence of
`k` tree bisections and reconnections from the first to a tree isomorphic to the second. -/
theorem tbrReachIn_of_agreementForest {k : ℕ} (hp : IsAgreementForest T U P)
    (he : P.parts.card = k + 1) : TBRReachIn k T U := by
  induction k generalizing T P with
  | zero =>
    have h0 : mafNumber T U ≤ 0 := Nat.sInf_le ⟨P, hp, he⟩
    exact ⟨fun _ => T, rfl, (mafNumber_isMetric T U U).1.mp (Nat.eq_zero_of_le_zero h0),
      fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨W, htw, Q, hq, heq⟩ := merge_step hp (by omega)
    obtain ⟨f, hf, hlast, hsteps⟩ := ih hq (by omega)
    refine ⟨Fin.cons T f, by simp, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hlast
    · intro i
      cases i using Fin.cases with
      | zero => simpa [hf] using htw
      | succ j => simpa [Fin.castSucc_succ] using hsteps j

private theorem step_bound (h : IsTBRStep T U) : mafNumber T U ≤ 1 := by
  obtain ⟨S, hs, hu, h₁, h₂⟩ := h
  obtain ⟨P, _, hp⟩ := optimal T U
  obtain ⟨A, ha⟩ := card_pos.mp (show 0 < P.parts.card by omega)
  obtain ⟨a, _⟩ := P.nonempty_of_mem_parts ha
  have hn := split_nonempty a hs
  have hc := split_nonempty a (compl_mem_edgeSplits hs)
  let F : Finpartition (univ : Finset X) := (Finpartition.indiscrete (a := S) hn.ne_empty).extend
    hc.ne_empty disjoint_compl_right (union_compl S)
  have parts : F.parts = {Sᶜ, S} := rfl
  have d {W : UnrootedBinaryTree X} (hw : S ∈ edgeSplits W) :
      Disjoint (spanVerts W S) (spanVerts W Sᶜ) :=
    (disjoint_spanVerts_iff_exists_split hn hc).mpr ⟨S, hw, Subset.rfl, Subset.rfl⟩
  refine Nat.sInf_le ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro C hC
    rw [parts, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact h₂
    · exact h₁
  · intro C hC D hD hne
    rw [parts, mem_insert, mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨(d hs).symm, (d hu).symm⟩
    · exact ⟨d hs, d hu⟩
    · exact (hne rfl).elim
  · rw [Finpartition.card_extend]
    simp [Finpartition.indiscrete]

/-- Every sequence of `k` tree bisections and reconnections from one unrooted binary tree
to a tree isomorphic to another bounds their maximum agreement forest number by `k`. -/
theorem mafNumber_le_of_tbrReachIn {k : ℕ} (h : TBRReachIn k T U) : mafNumber T U ≤ k := by
  induction k generalizing T with
  | zero =>
    obtain ⟨f, rfl, hi, _⟩ := h
    exact ((mafNumber_isMetric _ U U).1.mpr hi).le
  | succ k ih =>
    obtain ⟨f, rfl, hi, hs⟩ := h
    have tail : TBRReachIn k (f (Fin.succ 0)) U := by
      refine ⟨fun i => f i.succ, rfl, ?_, fun i => ?_⟩
      · simpa only [Fin.succ_last] using hi
      · simpa only [Fin.castSucc_succ] using hs i.succ
    have h₁ : mafNumber (f 0) (f (Fin.succ 0)) ≤ 1 := step_bound (hs 0)
    exact (mafNumber_isMetric (f 0) (f (Fin.succ 0)) U).2.2.trans
      ((Nat.add_le_add h₁ (ih tail)).trans_eq (Nat.add_comm 1 k))

/-- **TBR distance equals the maximum agreement forest number** (Allen and Steel 2001,
Theorem 2.13): for unrooted binary phylogenetic trees `T` and `T'` on the same taxa,
`d_TBR(T, T') = m(T, T')`.

Source: Allen and Steel (2001), Theorem 2.13. -/
public theorem tbrDist_eq_mafNumber (T T' : UnrootedBinaryTree X) :
    tbrDist T T' = mafNumber T T' := by
  obtain ⟨P, hp, he⟩ := optimal T T'
  have reach := tbrReachIn_of_agreementForest hp he
  exact le_antisymm (Nat.sInf_le reach) (mafNumber_le_of_tbrReachIn
    (Nat.sInf_mem (s := {k | TBRReachIn k T T'}) ⟨_, reach⟩))

end WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
