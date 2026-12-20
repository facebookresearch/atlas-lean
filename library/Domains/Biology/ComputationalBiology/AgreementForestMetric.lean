/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRDistanceShared
import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The metric of agreement forests

Refine two agreement forests by taking all nonempty intersections of their parts.
Disjointness of subtrees transfers through agreement on quartets. To count the
intersections, root the middle tree at a leaf. Each intersection can be charged to
the deeper of the two subtree roots. These charges are distinct, and both forests
use the root of the whole tree, saving one in the sum of their sizes.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The **maximum agreement forest number** `m(T, T')`: the least number of trees of an
agreement forest for `T` and `T'`, minus one. -/
noncomputable def mafNumber (T T' : UnrootedBinaryTree X) : ℕ :=
  sInf {k | ∃ F : Finpartition (Finset.univ : Finset X), IsAgreementForest T T' F ∧
    F.parts.card = k + 1}

variable {T U W : UnrootedBinaryTree X} {A B L : Finset X}

omit [Fintype X] [DecidableEq X] in
private theorem taxa_nonempty (T : UnrootedBinaryTree X) : Nonempty X := by
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  have : Nontrivial T.V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have h := SimpleGraph.degree_lt_card_verts (G := T.G) v
    by_cases hv : T.G.degree v = 1
    · omega
    · rw [T.degree_eq_three v hv] at h
      omega)
  obtain ⟨w, hw⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
  exact ⟨T.label.symm ⟨w, hw⟩⟩

omit [Fintype X] [DecidableEq X] in
private theorem leaf_mem (T : UnrootedBinaryTree X) {x : X} (hx : x ∈ A) :
    (T.label x : T.V) ∈ spanVerts T A :=
  ⟨x, hx, x, hx, .nil, by simp, by simp⟩

omit [Fintype X] [DecidableEq X] in
private theorem span_mono (T : UnrootedBinaryTree X) (h : A ⊆ B) :
    spanVerts T A ⊆ spanVerts T B := by
  rintro v ⟨x, hx, y, hy, hp⟩
  exact ⟨x, h hx, y, h hy, hp⟩

omit [Fintype X] [DecidableEq X] in
private theorem mem_span_of_dist {x y : X} {v : T.V} (hx : x ∈ A) (hy : y ∈ A)
    (h : T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y)) :
    v ∈ spanVerts T A := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x) v
  obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist v (T.label y)
  refine ⟨x, hx, y, hy, p.append q, (p.append q).isPath_of_length_eq_dist ?_, by simp⟩
  rw [SimpleGraph.Walk.length_append, hp, hq, h]

-- A path between two vertices on the same side cannot visit the opposite side:
-- going through the nearer endpoint of the edge would be strictly shorter.
omit [Fintype X] [DecidableEq X] in
private theorem path_side {p v s t z : T.V} (he : T.G.Adj p v)
    (hs : T.G.dist s v < T.G.dist s p) (ht : T.G.dist t v < T.G.dist t p)
    {q : T.G.Walk s t} (hq : q.IsPath) (hz : z ∈ q.support) :
    T.G.dist z v < T.G.dist z p := by
  obtain ⟨q', hq', hlen⟩ := T.isTree.connected.exists_path_of_dist s t
  have eq : q = q' := (T.isTree.existsUnique_path s t).unique hq hq'
  have h := dist_add_dist_le_length q hz
  rw [eq, hlen] at h
  rcases T.isTree.dist_eq_dist_add_one_of_adj z he with hzp | hzv
  · omega
  have hsp := (T.isTree.dist_eq_dist_add_one_of_adj s he).resolve_right (by omega)
  have htp := (T.isTree.dist_eq_dist_add_one_of_adj t he).resolve_right (by omega)
  have h₁ := dist_add_dist_of_cross T.isTree he.symm hsp hzv
  have h₂ := dist_add_dist_of_cross T.isTree he.symm htp hzv
  have h₃ := T.isTree.connected.dist_triangle (u := s) (v := v) (w := t)
  rw [SimpleGraph.dist_comm (u := z) (v := t)] at h
  rw [SimpleGraph.dist_comm (u := v) (v := t)] at h₃
  omega

omit [DecidableEq X] in
private theorem span_side {p v z : T.V} (he : T.G.Adj p v) (ha : A ⊆ edgeSide T p v)
    (hz : z ∈ spanVerts T A) : T.G.dist z v < T.G.dist z p := by
  obtain ⟨x, hx, y, hy, q, hq, hz⟩ := hz
  exact path_side (T := T) he (Finset.mem_filter.mp (ha hx)).2
    (Finset.mem_filter.mp (ha hy)).2 hq hz

-- If a span reaches across the edge from one of its leaves, it contains both endpoints.
omit [DecidableEq X] in
private theorem span_cross {p v z : T.V} {y : X} (he : T.G.Adj p v)
    (hz : z ∈ spanVerts T A) (hnear : T.G.dist z v < T.G.dist z p)
    (hy : y ∈ A) (hfar : y ∉ edgeSide T p v) : p ∈ spanVerts T A ∧ v ∈ spanVerts T A := by
  classical
  have hex : ∃ x ∈ A, x ∈ edgeSide T p v := by
    by_contra! hn
    have hs : A ⊆ edgeSide T v p := by
      rw [← compl_edgeSide T he]
      exact fun x hx => Finset.mem_compl.mpr (hn x hx)
    exact (not_lt_of_ge hnear.le) (span_side he.symm hs hz)
  obtain ⟨x, hx, hxv⟩ := hex
  simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and] at hxv hfar
  have hx' := (T.isTree.dist_eq_dist_add_one_of_adj (T.label x) he).resolve_right (by omega)
  have hy' := (T.isTree.dist_eq_dist_add_one_of_adj (T.label y) he).resolve_left (by omega)
  exact ⟨mem_span_of_dist hx hy (dist_add_dist_of_cross T.isTree he.symm hx' hy'),
    mem_span_of_dist hy hx (dist_add_dist_of_cross T.isTree he hy' hx')⟩

omit [Fintype X] [DecidableEq X] in
private theorem nearest_exists (T : UnrootedBinaryTree X) (a : X) (A : Finset X) :
    ∃ v : T.V, A.Nonempty → v ∈ spanVerts T A ∧
      ∀ z ∈ spanVerts T A, T.G.dist (T.label a) v ≤ T.G.dist (T.label a) z := by
  classical
  by_cases ha : A.Nonempty
  · obtain ⟨x, hx⟩ := ha
    let s := Finset.univ.filter (· ∈ spanVerts T A)
    have hs : s.Nonempty := ⟨T.label x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, leaf_mem T hx⟩⟩
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image (T.G.dist (T.label a)) hs
    exact ⟨v, fun _ => ⟨(Finset.mem_filter.mp hv).2,
      fun z hz => hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩⟩
  · exact ⟨T.label a, fun h => (ha h).elim⟩

-- The edge above the root v of A separates A from any span missing v that reaches
-- at least as high. In particular two intersecting spans contain the deeper root.
private theorem separating_split (a : X) {v z : T.V}
    (hv : v ∈ spanVerts T A)
    (hmin : ∀ u ∈ spanVerts T A, T.G.dist (T.label a) v ≤ T.G.dist (T.label a) u)
    (hz : z ∈ spanVerts T B) (hle : T.G.dist (T.label a) z ≤ T.G.dist (T.label a) v)
    (hnot : v ∉ spanVerts T B) : ∃ C ∈ edgeSplits T, A ⊆ C ∧ B ⊆ Cᶜ := by
  have hne : v ≠ z := fun heq => hnot (heq.symm ▸ hz)
  have hvne : v ≠ T.label a := by
    intro heq
    rw [heq, SimpleGraph.dist_self] at hle
    exact hne (heq.trans (T.isTree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)))
  obtain ⟨p, hvp, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hvne
  have he := hvp.symm
  symm at hd
  refine ⟨_, edgeSide_mem_edgeSplits T he, ?_, ?_⟩
  · intro y hy
    by_contra hn
    have hv' : T.G.dist v v < T.G.dist v p := by
      rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr he.symm]
      decide
    have hp := (span_cross he hv hv' hy hn).1
    have := hmin p hp
    omega
  · have hzp : T.G.dist z p < T.G.dist z v := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj z he with h | h
      · have hcross := dist_add_dist_of_cross T.isTree he hd h
        have hpos : T.G.dist v z ≠ 0 := mt T.isTree.connected.dist_eq_zero_iff.mp hne
        omega
      · omega
    rw [compl_edgeSide T he]
    intro y hy
    by_contra hn
    exact hnot (span_cross he.symm hz hzp hy hn).1

-- Repetitions within a pair cause no difficulty: the corresponding split condition
-- is then independent of the tree.
private theorem agree_all (h : RestrictionsAgree T U L) {a b c d : X}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) :
    DisplaysQuartet T a b c d ↔ DisplaysQuartet U a b c d := by
  by_cases hn : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hn
    exact h a ha b hb c hc d hd (by simp [hab, hac, had, hbc, hbd, hcd])
  · rw [displaysQuartet_iff_of_not_distinct T hn, displaysQuartet_iff_of_not_distinct U hn]

private theorem transfer_disjoint (h : RestrictionsAgree T U L) (ha : A ⊆ L) (hb : B ⊆ L)
    (hdis : Disjoint (spanVerts T A) (spanVerts T B)) :
    Disjoint (spanVerts U A) (spanVerts U B) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, ha', b, hb', q, hq, hz⟩ ⟨c, hc, d, hd, r, hr, hz'⟩
  obtain ⟨v, hv⟩ := nearest_exists T c A
  obtain ⟨hva, hmin⟩ := hv ⟨a, ha'⟩
  obtain ⟨C, hC, hac, hbc⟩ := separating_split c hva hmin (leaf_mem T hc)
    (by simp) (Set.disjoint_left.mp hdis hva)
  have hqT : DisplaysQuartet T a b c d :=
    ⟨C, hC, hac ha', hac hb', Finset.mem_compl.mp (hbc hc), Finset.mem_compl.mp (hbc hd)⟩
  obtain ⟨D, hD, had, hbd, hcd, hdd⟩ := (agree_all h (ha ha') (ha hb') (hb hc) (hb hd)).mp hqT
  obtain ⟨⟨p, w⟩, he, rfl⟩ := Finset.mem_image.mp hD
  have hpw : U.G.Adj p w := (Finset.mem_filter.mp he).2
  have h₁ := path_side (T := U) hpw (Finset.mem_filter.mp had).2 (Finset.mem_filter.mp hbd).2 hq hz
  have hc' : c ∈ edgeSide U w p := by rw [← compl_edgeSide U hpw]; exact Finset.mem_compl.mpr hcd
  have hd' : d ∈ edgeSide U w p := by rw [← compl_edgeSide U hpw]; exact Finset.mem_compl.mpr hdd
  exact (not_lt_of_ge h₁.le) (path_side (T := U) hpw.symm (Finset.mem_filter.mp hc').2
    (Finset.mem_filter.mp hd').2 hr hz')

variable {P Q : Finpartition (Finset.univ : Finset X)}

private theorem forest_symm (h : IsAgreementForest T U P) : IsAgreementForest U T P :=
  ⟨fun L hL a ha b hb c hc d hd hn => (h.1 L hL a ha b hb c hc d hd hn).symm,
    fun A ha B hb hne => (h.2 A ha B hb hne).symm⟩

omit [Fintype X] in
private theorem inf_part {s : Finset X} {P Q : Finpartition s} (h : L ∈ (P ⊓ Q).parts) :
    ∃ A ∈ P.parts, ∃ B ∈ Q.parts, L = A ∩ B := by
  rw [Finpartition.parts_inf] at h
  obtain ⟨⟨A, B⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
  exact ⟨A, (Finset.mem_product.mp hab).1, B, (Finset.mem_product.mp hab).2, rfl⟩

private theorem refine_disjoint (hp : IsAgreementForest T U P) (hq : IsAgreementForest U W Q)
    {A' B' : Finset X} (ha : A ∈ P.parts) (ha' : A' ∈ P.parts)
    (hb : B ∈ Q.parts) (hb' : B' ∈ Q.parts) (hne : A ∩ B ≠ A' ∩ B') :
    Disjoint (spanVerts T (A ∩ B)) (spanVerts T (A' ∩ B')) := by
  by_cases he : A = A'
  · subst A'
    have hbb : B ≠ B' := fun e => hne (by rw [e])
    exact transfer_disjoint ((forest_symm hp).1 A ha) Finset.inter_subset_left
      Finset.inter_subset_left ((hq.2 B hb B' hb' hbb).1.mono
        (span_mono U Finset.inter_subset_right) (span_mono U Finset.inter_subset_right))
  · exact (hp.2 A ha A' ha' he).1.mono (span_mono T Finset.inter_subset_left)
      (span_mono T Finset.inter_subset_left)

private theorem forest_inf (hp : IsAgreementForest T U P) (hq : IsAgreementForest U W Q) :
    IsAgreementForest T W (P ⊓ Q) := by
  constructor
  · intro L hL
    obtain ⟨A, ha, B, hb, rfl⟩ := inf_part hL
    intro a ha' b hb' c hc d hd hn
    simp only [Finset.mem_inter] at ha' hb' hc hd
    exact (hp.1 A ha a ha'.1 b hb'.1 c hc.1 d hd.1 hn).trans
      (hq.1 B hb a ha'.2 b hb'.2 c hc.2 d hd.2 hn)
  · intro L hL M hM hne
    obtain ⟨A, ha, B, hb, rfl⟩ := inf_part hL
    obtain ⟨A', ha', B', hb', rfl⟩ := inf_part hM
    refine ⟨refine_disjoint hp hq ha ha' hb hb' hne, ?_⟩
    rw [Finset.inter_comm A B, Finset.inter_comm A' B'] at hne ⊢
    exact refine_disjoint (forest_symm hq) (forest_symm hp) hb hb' ha ha' hne

omit [Fintype X] in
private theorem deeper_mem (a : X) {v z : T.V} (hv : v ∈ spanVerts T A)
    (hmin : ∀ u ∈ spanVerts T A, T.G.dist (T.label a) v ≤ T.G.dist (T.label a) u)
    (hz : z ∈ spanVerts T B) (hle : T.G.dist (T.label a) z ≤ T.G.dist (T.label a) v)
    (hab : (A ∩ B).Nonempty) : v ∈ spanVerts T B := by
  let : Fintype X := Fintype.ofEquiv _ T.label.symm
  by_contra hn
  obtain ⟨C, _, ha, hb⟩ := separating_split a hv hmin hz hle hn
  obtain ⟨x, hx⟩ := hab
  exact Finset.mem_compl.mp (hb (Finset.mem_inter.mp hx).2) (ha (Finset.mem_inter.mp hx).1)

private theorem card_inf (hp : IsAgreementForest T U P) (hq : IsAgreementForest U W Q) :
    (P ⊓ Q).parts.card + 1 ≤ P.parts.card + Q.parts.card := by
  classical
  obtain ⟨a⟩ := taxa_nonempty U
  choose root hroot using nearest_exists U a
  let roots (F : Finpartition (Finset.univ : Finset X)) := F.parts.image root
  have common (F : Finpartition (Finset.univ : Finset X)) : (U.label a : U.V) ∈ roots F := by
    obtain ⟨A, ha, hax⟩ := F.exists_mem (Finset.mem_univ a)
    have hle := (hroot A ⟨a, hax⟩).2 _ (leaf_mem U hax)
    rw [SimpleGraph.dist_self] at hle
    exact Finset.mem_image.mpr ⟨A, ha,
      (U.isTree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)).symm⟩
  have charge : ∀ L ∈ (P ⊓ Q).parts, ∃ v ∈ roots P ∪ roots Q,
      ∃ A ∈ P.parts, ∃ B ∈ Q.parts, L = A ∩ B ∧ v ∈ spanVerts U A ∧ v ∈ spanVerts U B := by
    intro L hL
    have hne := (P ⊓ Q).nonempty_of_mem_parts hL
    obtain ⟨A, ha, B, hb, rfl⟩ := inf_part hL
    obtain ⟨hva, hma⟩ := hroot A (P.nonempty_of_mem_parts ha)
    obtain ⟨hvb, hmb⟩ := hroot B (Q.nonempty_of_mem_parts hb)
    rcases le_total (U.G.dist (U.label a) (root B)) (U.G.dist (U.label a) (root A)) with h | h
    · exact ⟨root A, Finset.mem_union_left _ (Finset.mem_image_of_mem root ha),
        A, ha, B, hb, rfl, hva, deeper_mem a hva hma hvb h hne⟩
    · rw [Finset.inter_comm] at hne
      exact ⟨root B, Finset.mem_union_right _ (Finset.mem_image_of_mem root hb),
        A, ha, B, hb, rfl, deeper_mem a hvb hmb hva h hne, hvb⟩
  have : Nonempty U.V := U.isTree.connected.nonempty
  choose! f hf using charge
  have bound : (P ⊓ Q).parts.card ≤ (roots P ∪ roots Q).card := by
    refine Finset.card_le_card_of_injOn f (fun L hL => (hf L hL).1) ?_
    intro L hL M hM he
    obtain ⟨A, ha, B, hb, e, h₁, h₂⟩ := (hf L hL).2
    obtain ⟨A', ha', B', hb', e', h₃, h₄⟩ := (hf M hM).2
    rw [he] at h₁ h₂
    have ea : A = A' := by
      by_contra hn
      exact Set.disjoint_left.mp (hp.2 A ha A' ha' hn).2 h₁ h₃
    have eb : B = B' := by
      by_contra hn
      exact Set.disjoint_left.mp (hq.2 B hb B' hb' hn).1 h₂ h₄
    rw [e, e', ea, eb]
  have hpos : 0 < (roots P ∩ roots Q).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨common P, common Q⟩⟩
  have hsum := Finset.card_union_add_card_inter (roots P) (roots Q)
  have hp' : (roots P).card ≤ P.parts.card := Finset.card_image_le
  have hq' : (roots Q).card ≤ Q.parts.card := Finset.card_image_le
  omega

omit [Fintype X] [DecidableEq X] in
private theorem singleton_vertex {x : X} {v : T.V} (hv : v ∈ spanVerts T {x}) :
    v = T.label x := by
  obtain ⟨a, ha, b, hb, p, hp, hv⟩ := hv
  simp only [Finset.mem_singleton] at ha hb
  subst a b
  have he : p = .nil := (T.isTree.existsUnique_path _ _).unique hp .nil
  simpa [he] using hv

private theorem forest_bot (T U : UnrootedBinaryTree X) : IsAgreementForest T U ⊥ := by
  constructor
  · intro L hL a ha b hb c hc d hd hn
    obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hL
    simp only [Finset.mem_singleton] at ha hb
    exact False.elim ((List.nodup_cons.mp hn).1 (by simp [ha, hb]))
  · intro L hL M hM hne
    obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hL
    obtain ⟨y, _, rfl⟩ := Finpartition.mem_bot_iff.mp hM
    have hd (S : UnrootedBinaryTree X) : Disjoint (spanVerts S {x}) (spanVerts S {y}) := by
      rw [Set.disjoint_left]
      intro v hx hy
      have he := (singleton_vertex hx).symm.trans (singleton_vertex hy)
      exact hne (by rw [S.label.injective (Subtype.ext he)])
    exact ⟨hd T, hd U⟩

private theorem parts_pos (T : UnrootedBinaryTree X)
    (P : Finpartition (Finset.univ : Finset X)) : 0 < P.parts.card := by
  obtain ⟨a⟩ := taxa_nonempty T
  obtain ⟨A, ha, _⟩ := P.exists_mem (Finset.mem_univ a)
  exact Finset.card_pos.mpr ⟨A, ha⟩

private theorem optimal (T U : UnrootedBinaryTree X) :
    ∃ P : Finpartition (Finset.univ : Finset X), IsAgreementForest T U P ∧
      P.parts.card = mafNumber T U + 1 := by
  refine Nat.sInf_mem (s := {k | ∃ F : Finpartition (Finset.univ : Finset X),
    IsAgreementForest T U F ∧ F.parts.card = k + 1}) ?_
  exact ⟨(⊥ : Finpartition (Finset.univ : Finset X)).parts.card - 1,
    ⊥, forest_bot T U, (Nat.sub_add_cancel (parts_pos T ⊥)).symm⟩

private theorem maf_le (hp : IsAgreementForest T U P) : mafNumber T U + 1 ≤ P.parts.card := by
  have e := Nat.sub_add_cancel (parts_pos T P)
  have h : mafNumber T U ≤ P.parts.card - 1 := Nat.sInf_le ⟨P, hp, e.symm⟩
  omega

private theorem zero_iff_iso (T U : UnrootedBinaryTree X) : mafNumber T U = 0 ↔ T.Iso U := by
  obtain ⟨a⟩ := taxa_nonempty T
  constructor
  · intro h
    obtain ⟨P, hp, he⟩ := optimal T U
    rw [h, zero_add, Finset.card_eq_one] at he
    obtain ⟨L, hL⟩ := he
    have hmem (x : X) : x ∈ L := by
      obtain ⟨A, ha, hx⟩ := P.exists_mem (Finset.mem_univ x)
      rw [hL, Finset.mem_singleton] at ha
      exact ha ▸ hx
    exact iso_of_displaysQuartet_iff a fun x y z =>
      agree_all (hp.1 L (by simp [hL])) (hmem x) (hmem y) (hmem z) (hmem a)
  · intro h
    have hs : edgeSplits T = edgeSplits U := by
      rw [← splitSet_eq_edgeSplits T a, ← splitSet_eq_edgeSplits U a]
      unfold splitSet
      rw [clusterSet_eq_of_iso h a]
    have hn : (Finset.univ : Finset X) ≠ ⊥ := Finset.Nonempty.ne_empty ⟨a, Finset.mem_univ _⟩
    have hp : IsAgreementForest T U (Finpartition.indiscrete hn) := by
      constructor
      · intro L _ b _ c _ d _ e _ _
        unfold DisplaysQuartet
        rw [hs]
      · simp [Finpartition.indiscrete]
    have hle := maf_le hp
    simpa [Finpartition.indiscrete] using hle

private theorem maf_le_swap (T U : UnrootedBinaryTree X) : mafNumber T U ≤ mafNumber U T := by
  obtain ⟨P, hp, he⟩ := optimal U T
  have := maf_le (forest_symm hp)
  omega

/-- **The maximum agreement forest number is a metric** on isomorphism classes (Allen and Steel
2001, Theorem 2.13, "in particular"): it vanishes exactly on isomorphic trees, is symmetric and
satisfies the triangle inequality.

Source: Allen and Steel (2001), Theorem 2.13. -/
public theorem mafNumber_isMetric (T T' T'' : UnrootedBinaryTree X) :
    (mafNumber T T' = 0 ↔ T.Iso T') ∧ mafNumber T T' = mafNumber T' T ∧
      mafNumber T T'' ≤ mafNumber T T' + mafNumber T' T'' := by
  refine ⟨zero_iff_iso T T', le_antisymm (maf_le_swap T T') (maf_le_swap T' T), ?_⟩
  obtain ⟨P, hp, ep⟩ := optimal T T'
  obtain ⟨Q, hq, eq⟩ := optimal T' T''
  have hbound := card_inf hp hq
  have hmin := maf_le (forest_inf hp hq)
  omega

end WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
