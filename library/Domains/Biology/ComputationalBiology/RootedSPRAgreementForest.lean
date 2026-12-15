/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs

/-!
# The rooted subtree prune and regraft distance equals the maximum agreement forest number

The proof of Bordewich and Semple (2005), Theorem 2.1, for the definitions of
`CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs`.

Every declaration except the theorem is private.

Sources: M. Bordewich and C. Semple, "On the computational complexity of the rooted subtree
prune and regraft distance", Annals of Combinatorics 8 (2005) 409-423,
doi:10.1007/s00026-004-0229-z, Theorem 2.1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

/-! ### Paths in a tree, by distances -/

section Paths

variable {V : Type} {G : SimpleGraph V}

/-- A vertex on a walk splits its length into two parts, each at least a distance. -/
private theorem dist_add_dist_le_length {x y a : V} (q : G.Walk x y) (ha : a ∈ q.support) :
    G.dist x a + G.dist a y ≤ q.length := by
  classical
  have h := congrArg SimpleGraph.Walk.length (q.take_spec ha)
  rw [SimpleGraph.Walk.length_append] at h
  have h1 := SimpleGraph.dist_le (q.takeUntil a ha)
  have h2 := SimpleGraph.dist_le (q.dropUntil a ha)
  omega

/-- In a tree every path has the length of the distance between its ends. -/
private theorem length_eq_dist (hG : G.IsTree) {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    p.length = G.dist x y := by
  obtain ⟨q, hq, hql⟩ := hG.connected.exists_path_of_dist x y
  have := congrArg (fun r : G.Path x y => r.1.length)
    ((hG.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)
  simpa [hql] using this

/-- `z` lies on the path from `u` to `w`. -/
private def OnPath (G : SimpleGraph V) (u w z : V) : Prop :=
  ∃ p : G.Walk u w, p.IsPath ∧ z ∈ p.support

/-- In a tree, a vertex lies on the path between two vertices exactly when the distances
through it add up. -/
private theorem onPath_iff (hG : G.IsTree) {u w z : V} :
    OnPath G u w z ↔ G.dist u z + G.dist z w = G.dist u w := by
  constructor
  · rintro ⟨p, hp, hz⟩
    have h1 := dist_add_dist_le_length p hz
    rw [length_eq_dist hG hp] at h1
    have h2 := hG.connected.dist_triangle (u := u) (v := z) (w := w)
    omega
  · intro h
    classical
    obtain ⟨q₁, hq₁, hl₁⟩ := hG.connected.exists_path_of_dist u z
    obtain ⟨q₂, hq₂, hl₂⟩ := hG.connected.exists_path_of_dist z w
    refine ⟨q₁.append q₂, SimpleGraph.Walk.isPath_append_of_isPath hq₁ hq₂ fun a ha ha' => ?_,
      by simp⟩
    have h1 := dist_add_dist_le_length q₁ ha
    have h2 := dist_add_dist_le_length q₂ ha'
    have h3 := hG.connected.dist_triangle (u := u) (v := a) (w := w)
    have e1 : G.dist a z = G.dist z a := SimpleGraph.dist_comm
    have e2 : G.dist a u = G.dist u a := SimpleGraph.dist_comm
    have : G.dist z a = 0 := by omega
    exact ((hG.connected.dist_eq_zero_iff).mp this).symm

/-- The path from `u` to `w` is covered by the paths from `u` to `c` and from `c` to `w`. -/
private theorem onPath_tri (hG : G.IsTree) {u w c z : V} (h : OnPath G u w z) :
    OnPath G u c z ∨ OnPath G c w z := by
  classical
  obtain ⟨p, hp, hz⟩ := h
  obtain ⟨q₁, hq₁, -⟩ := hG.connected.exists_path_of_dist u c
  obtain ⟨q₂, hq₂, -⟩ := hG.connected.exists_path_of_dist c w
  have hsub : p.support ⊆ (q₁.append q₂).support := by
    have h1 : (q₁.append q₂).bypass.IsPath := (q₁.append q₂).bypass_isPath
    have h2 : p = (q₁.append q₂).bypass :=
      congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u w).elim ⟨p, hp⟩ ⟨_, h1⟩)
    rw [h2]
    exact (q₁.append q₂).support_bypass_subset_support
  have := hsub hz
  rw [SimpleGraph.Walk.support_append, List.mem_append] at this
  rcases this with h | h
  · exact Or.inl ⟨q₁, hq₁, h⟩
  · exact Or.inr ⟨q₂, hq₂, List.mem_of_mem_tail h⟩

/-- Crossing an edge: in a tree, if `s` is closer to `p` than to its neighbour `v`, and `w` is
closer to `v` than to `p`, then `v` lies on the path from `s` to `w`. -/
private theorem dist_add_dist_of_cross (hG : G.IsTree) {s w p v : V} (hpv : G.Adj p v)
    (hs : G.dist s v = G.dist s p + 1) (hw : G.dist w p = G.dist w v + 1) :
    G.dist s v + G.dist v w = G.dist s w := by
  obtain ⟨q₁, hq₁, hl₁⟩ := hG.connected.exists_path_of_dist s p
  obtain ⟨q₂, hq₂, hl₂⟩ := hG.connected.exists_path_of_dist v w
  have hpq₂ : p ∉ q₂.support := by
    intro hm
    have := dist_add_dist_le_length q₂ hm
    have e1 : G.dist p w = G.dist w p := SimpleGraph.dist_comm
    have e2 : G.dist v w = G.dist w v := SimpleGraph.dist_comm
    omega
  have hpath : (q₁.append (SimpleGraph.Walk.cons hpv q₂)).IsPath := by
    refine SimpleGraph.Walk.isPath_append_of_isPath hq₁ (hq₂.cons hpq₂) fun a ha ha' => ?_
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · rfl
    exfalso
    have h1 := dist_add_dist_le_length q₁ ha
    have h2 := dist_add_dist_le_length q₂ ha'
    have h3 := hG.connected.dist_triangle (u := s) (v := a) (w := v)
    have h4 := hG.connected.dist_triangle (u := w) (v := a) (w := p)
    have e1 : G.dist a v = G.dist v a := SimpleGraph.dist_comm
    have e2 : G.dist w a = G.dist a w := SimpleGraph.dist_comm
    have e3 : G.dist w v = G.dist v w := SimpleGraph.dist_comm
    omega
  have hlen := length_eq_dist hG hpath
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hl₁, hl₂] at hlen
  have e : G.dist v w = G.dist w v := SimpleGraph.dist_comm
  omega

/-- A neighbour one step closer to `w` lies on the path from `w` to `v`. -/
private theorem onPath_adj (hG : G.IsTree) {w m m' : V} (hmm' : G.Adj m m')
    (h : G.dist w m = G.dist w m' + 1) : OnPath G w m m' := by
  rw [onPath_iff hG]
  have : G.dist m' m = 1 := by
    rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hmm'
  omega

end Paths

/-! ### Spanning subtrees and the sides of an edge -/

section Span

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- Membership in the minimal spanning subtree, written with `OnPath`. -/
private theorem mem_spanVerts_iff (T : UnrootedBinaryTree X) (L : Finset X) (v : T.V) :
    v ∈ spanVerts T L ↔ ∃ x ∈ L, ∃ y ∈ L, OnPath T.G (T.label x : T.V) (T.label y : T.V) v :=
  Iff.rfl

omit [Fintype X] [DecidableEq X] in
/-- The leaf of a taxon lies in the subtree spanned by any set containing it. -/
private theorem label_mem_spanVerts (T : UnrootedBinaryTree X) {L : Finset X} {x : X}
    (hx : x ∈ L) : (T.label x : T.V) ∈ spanVerts T L :=
  ⟨x, hx, x, hx, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- A vertex on the path from `a` to a vertex of the path from `a` to `b` lies on the latter. -/
private theorem onPath_left {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {a b u z : V}
    (hu : OnPath G a b u) (hz : OnPath G a u z) : OnPath G a b z := by
  rw [onPath_iff hG] at hu hz ⊢
  have h1 := hG.connected.dist_triangle (u := z) (v := u) (w := b)
  have h2 := hG.connected.dist_triangle (u := a) (v := z) (w := b)
  have e1 : G.dist z u = G.dist u z := SimpleGraph.dist_comm
  omega

/-- A vertex on the path from a vertex of the path from `a` to `b` to `b` lies on the latter. -/
private theorem onPath_right {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {a b u z : V}
    (hu : OnPath G a b u) (hz : OnPath G u b z) : OnPath G a b z := by
  rw [onPath_iff hG] at hu hz ⊢
  have h1 := hG.connected.dist_triangle (u := a) (v := u) (w := z)
  have h2 := hG.connected.dist_triangle (u := a) (v := z) (w := b)
  omega

omit [Fintype X] [DecidableEq X] in
/-- The subtree spanned by a set of taxa is closed under taking paths. -/
private theorem spanVerts_onPath (T : UnrootedBinaryTree X) {L : Finset X} {u w z : T.V}
    (hu : u ∈ spanVerts T L) (hw : w ∈ spanVerts T L) (hz : OnPath T.G u w z) :
    z ∈ spanVerts T L := by
  obtain ⟨x₁, hx₁, y₁, hy₁, hu'⟩ := hu
  obtain ⟨x₂, hx₂, y₂, hy₂, hw'⟩ := hw
  rcases onPath_tri (c := (T.label x₁ : T.V)) T.isTree hz with h | h
  · refine ⟨x₁, hx₁, y₁, hy₁, onPath_left T.isTree hu' ?_⟩
    rw [onPath_iff T.isTree] at h ⊢
    have e1 : T.G.dist u (T.label x₁ : T.V) = T.G.dist (T.label x₁ : T.V) u :=
      SimpleGraph.dist_comm
    have e2 : T.G.dist u z = T.G.dist z u := SimpleGraph.dist_comm
    have e3 : T.G.dist z (T.label x₁ : T.V) = T.G.dist (T.label x₁ : T.V) z :=
      SimpleGraph.dist_comm
    omega
  · rcases onPath_tri (c := (T.label x₂ : T.V)) T.isTree h with h' | h'
    · exact ⟨x₁, hx₁, x₂, hx₂, h'⟩
    · exact ⟨x₂, hx₂, y₂, hy₂, onPath_left T.isTree hw' h'⟩

omit [DecidableEq X] in
/-- A taxon is on the side of an edge exactly when its leaf is closer to that end. -/
private theorem mem_edgeSide_iff (T : UnrootedBinaryTree X) (p v : T.V) (x : X) :
    x ∈ edgeSide T p v ↔ T.G.dist (T.label x : T.V) v < T.G.dist (T.label x : T.V) p := by
  simp [edgeSide]

omit [DecidableEq X] in
/-- The spanning subtree of taxa all on one side of an edge stays on that side. -/
private theorem spanVerts_side (T : UnrootedBinaryTree X) {L : Finset X} {p v : T.V}
    (hpv : T.G.Adj p v) (hL : L ⊆ edgeSide T p v) {z : T.V} (hz : z ∈ spanVerts T L) :
    T.G.dist z v < T.G.dist z p := by
  obtain ⟨x, hx, y, hy, hxy'⟩ := hz
  have hxy := (onPath_iff T.isTree).mp hxy'
  by_contra hcon
  have hzv : T.G.dist z v = T.G.dist z p + 1 := by
    rcases T.isTree.dist_eq_dist_add_one_of_adj z hpv with h | h <;> omega
  have hx' := (mem_edgeSide_iff T p v x).mp (hL hx)
  have hy' := (mem_edgeSide_iff T p v y).mp (hL hy)
  have hxp : T.G.dist (T.label x : T.V) p = T.G.dist (T.label x : T.V) v + 1 := by
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label x : T.V) hpv with h | h <;> omega
  have hyp : T.G.dist (T.label y : T.V) p = T.G.dist (T.label y : T.V) v + 1 := by
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label y : T.V) hpv with h | h <;> omega
  have c1 := dist_add_dist_of_cross T.isTree hpv hzv hxp
  have c2 := dist_add_dist_of_cross T.isTree hpv hzv hyp
  have t1 := T.isTree.connected.dist_triangle (u := (T.label x : T.V)) (v := v)
    (w := (T.label y : T.V))
  have e1 : T.G.dist z (T.label x : T.V) = T.G.dist (T.label x : T.V) z := SimpleGraph.dist_comm
  have e2 : T.G.dist z (T.label y : T.V) = T.G.dist (T.label y : T.V) z := SimpleGraph.dist_comm
  have e3 : T.G.dist v (T.label x : T.V) = T.G.dist (T.label x : T.V) v := SimpleGraph.dist_comm
  have e4 : T.G.dist v (T.label y : T.V) = T.G.dist (T.label y : T.V) v := SimpleGraph.dist_comm
  omega

/-- Spanning subtrees of taxa separated by an edge split are vertex-disjoint. -/
private theorem disjoint_spanVerts_of_split (T : UnrootedBinaryTree X) {L₁ L₂ B : Finset X}
    (hB : B ∈ edgeSplits T) (hL₁ : L₁ ⊆ B) (hL₂ : Disjoint L₂ B) :
    Disjoint (spanVerts T L₁) (spanVerts T L₂) := by
  obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hB
  have hadj : T.G.Adj p v := (Finset.mem_filter.mp hpv).2
  have hL₂' : L₂ ⊆ edgeSide T v p := by
    intro z hz
    rw [← compl_edgeSide T hadj, Finset.mem_compl]
    exact Finset.disjoint_left.mp hL₂ hz
  rw [Set.disjoint_left]
  intro z hz hz'
  have k1 := spanVerts_side T hadj hL₁ hz
  have k2 := spanVerts_side T hadj.symm hL₂' hz'
  omega

/-- **For two nonempty sets of taxa, vertex-disjoint spanning subtrees are exactly the ones an edge
split separates.** This is the direction that finds the split; the converse is
`disjoint_spanVerts_of_split`. For the empty set and the set of all taxa the spanning subtrees are
disjoint, but no split separates them, since both sides of an edge have leaves. -/
private theorem exists_split_of_disjoint_spanVerts (T : UnrootedBinaryTree X) {L₁ L₂ : Finset X}
    (h₁ : L₁.Nonempty) (h₂ : L₂.Nonempty)
    (hdisj : Disjoint (spanVerts T L₁) (spanVerts T L₂)) :
    ∃ B ∈ edgeSplits T, L₁ ⊆ B ∧ Disjoint L₂ B := by
  classical
  revert hdisj
  · intro hdisj
    obtain ⟨y, hy⟩ := h₂
    obtain ⟨x, hx⟩ := h₁
    have hne : (Finset.univ.filter (· ∈ spanVerts T L₁)).Nonempty :=
      ⟨(T.label x : T.V), by simpa using label_mem_spanVerts T hx⟩
    obtain ⟨m, hmmem, hmin⟩ := Finset.exists_min_image _
      (fun v : T.V => T.G.dist v (T.label y : T.V)) hne
    rw [Finset.mem_filter] at hmmem
    have hm : m ∈ spanVerts T L₁ := hmmem.2
    have hmy : m ≠ (T.label y : T.V) := by
      rintro rfl
      exact Set.disjoint_left.mp hdisj hm (label_mem_spanVerts T hy)
    obtain ⟨m', hmm', hdm'⟩ := SimpleGraph.exists_parent T.isTree.connected hmy
    refine ⟨edgeSide T m' m, Finset.mem_image.mpr
      ⟨(m', m), Finset.mem_filter.mpr ⟨by simp, hmm'.symm⟩, rfl⟩, ?_, ?_⟩
    · intro z hz
      rw [mem_edgeSide_iff]
      by_contra hcon
      have hzm : T.G.dist (T.label z : T.V) m = T.G.dist (T.label z : T.V) m' + 1 := by
        rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label z : T.V) hmm' with h | h <;> omega
      have hon := onPath_adj T.isTree hmm' hzm
      have : m' ∈ spanVerts T L₁ :=
        spanVerts_onPath T (label_mem_spanVerts T hz) hm hon
      have := hmin m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
      have e1 : T.G.dist m (T.label y : T.V) = T.G.dist (T.label y : T.V) m :=
        SimpleGraph.dist_comm
      have e2 : T.G.dist m' (T.label y : T.V) = T.G.dist (T.label y : T.V) m' :=
        SimpleGraph.dist_comm
      omega
    · rw [Finset.disjoint_left]
      intro w hw hwB
      rw [mem_edgeSide_iff] at hwB
      have hwm : T.G.dist (T.label w : T.V) m' = T.G.dist (T.label w : T.V) m + 1 := by
        rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label w : T.V) hmm'.symm with h | h <;>
          omega
      have hym : T.G.dist (T.label y : T.V) m = T.G.dist (T.label y : T.V) m' + 1 := by omega
      have hcross := dist_add_dist_of_cross T.isTree hmm'.symm hym hwm
      have : m ∈ spanVerts T L₂ := ⟨y, hy, w, hw, (onPath_iff T.isTree).mpr hcross⟩
      exact Set.disjoint_left.mp hdisj hm this

omit [Fintype X] [DecidableEq X] in
/-- The subtree spanned by one taxon is its leaf. -/
private theorem spanVerts_singleton (T : UnrootedBinaryTree X) (x : X) :
    spanVerts T {x} = {(T.label x : T.V)} := by
  ext v
  constructor
  · rintro ⟨a, ha, b, hb, p, hp, hv⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    rw [SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp)] at hv
    simpa using hv
  · rintro hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact label_mem_spanVerts T (Finset.mem_singleton_self x)

omit [Fintype X] [DecidableEq X] in
/-- The spanning subtree grows with the set of taxa. -/
private theorem spanVerts_mono (T : UnrootedBinaryTree X) {L L' : Finset X} (h : L ⊆ L') :
    spanVerts T L ⊆ spanVerts T L' := by
  rintro v ⟨x, hx, y, hy, hp⟩
  exact ⟨x, h hx, y, h hy, hp⟩

end Span

/-! ### Restricting a binary hierarchy -/

section Restrict

variable {α : Type} [DecidableEq α]

/-- The restriction of a cluster system to a set of taxa. -/
private def restr (H : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  (H.image (· ∩ W)).erase ∅

private theorem mem_restr {H : Finset (Finset α)} {W C : Finset α} :
    C ∈ restr H W ↔ C ≠ ∅ ∧ ∃ D ∈ H, D ∩ W = C := by
  simp [restr, eq_comm]

/-- **The restriction of a binary hierarchy to a nonempty subset of its ground set is a binary
hierarchy on that subset.** The restriction to the empty set is empty, and a hierarchy contains its
ground set. -/
private theorem isBinaryHierarchy_restr {S W : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hW : W ⊆ S) (hWne : W.Nonempty) :
    IsBinaryHierarchy W (restr H W) := by
  obtain ⟨hS, hsub, hsing, hlam, hsplit⟩ := hH
  refine ⟨mem_restr.mpr ⟨hWne.ne_empty, S, hS, Finset.inter_eq_right.mpr hW⟩, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hne, D, -, rfl⟩ := mem_restr.mp hC
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne, Finset.inter_subset_right⟩
  · intro x hx
    exact mem_restr.mpr ⟨by simp, {x}, hsing x (hW hx), by simp [hx]⟩
  · intro C hC D hD
    obtain ⟨-, C', hC', rfl⟩ := mem_restr.mp hC
    obtain ⟨-, D', hD', rfl⟩ := mem_restr.mp hD
    rcases hlam C' hC' D' hD' with h | h | h
    · exact Or.inl (Finset.inter_subset_inter_right h)
    · exact Or.inr (Or.inl (Finset.inter_subset_inter_right h))
    · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))
  · -- every member with two or more elements splits
    suffices h : ∀ n (C' : Finset α), C'.card ≤ n → C' ∈ H → 1 < (C' ∩ W).card →
        ∃ D₁ ∈ restr H W, ∃ D₂ ∈ restr H W, Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = C' ∩ W by
      intro C hC hc
      obtain ⟨-, C', hC', rfl⟩ := mem_restr.mp hC
      exact h C'.card C' le_rfl hC' hc
    intro n
    induction n with
    | zero =>
      intro C' hcard hC' hc
      have : C' = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [this] at hc
    | succ n ih =>
      intro C' hcard hC' hc
      have hC'card : 1 < C'.card := lt_of_lt_of_le hc (Finset.card_le_card Finset.inter_subset_left)
      obtain ⟨E₁, hE₁, E₂, hE₂, hd, hu⟩ := hsplit C' hC' hC'card
      have hne₁ := (hsub E₁ hE₁).1
      have hne₂ := (hsub E₂ hE₂).1
      have hcard₁ : E₁.card ≤ n := by
        have : E₁.card + E₂.card = C'.card := by
          rw [← hu, Finset.card_union_of_disjoint hd]
        have := hne₂.card_pos
        omega
      have hcard₂ : E₂.card ≤ n := by
        have : E₁.card + E₂.card = C'.card := by
          rw [← hu, Finset.card_union_of_disjoint hd]
        have := hne₁.card_pos
        omega
      have hsplitW : (E₁ ∩ W) ∪ (E₂ ∩ W) = C' ∩ W := by
        rw [← Finset.union_inter_distrib_right, hu]
      by_cases h₁ : (E₁ ∩ W) = ∅
      · rw [← hsplitW, h₁, Finset.empty_union] at hc ⊢
        exact ih E₂ hcard₂ hE₂ hc
      by_cases h₂ : (E₂ ∩ W) = ∅
      · rw [← hsplitW, h₂, Finset.union_empty] at hc ⊢
        exact ih E₁ hcard₁ hE₁ hc
      exact ⟨E₁ ∩ W, mem_restr.mpr ⟨h₁, E₁, hE₁, rfl⟩, E₂ ∩ W,
        mem_restr.mpr ⟨h₂, E₂, hE₂, rfl⟩,
        hd.mono Finset.inter_subset_left Finset.inter_subset_left, hsplitW⟩

/-- Triplets inside the restricting set are the same before and after restriction. -/
private theorem displaysTriplet_restr {W : Finset α} {H : Finset (Finset α)}
    {x y z : α} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    DisplaysTriplet (restr H W) ⟨x, y, z⟩ ↔ DisplaysTriplet H ⟨x, y, z⟩ := by
  constructor
  · rintro ⟨C, hC, hxC, hyC, hzC⟩
    obtain ⟨-, D, hD, rfl⟩ := mem_restr.mp hC
    exact ⟨D, hD, (Finset.mem_inter.mp hxC).1, (Finset.mem_inter.mp hyC).1,
      fun h => hzC (Finset.mem_inter.mpr ⟨h, hz⟩)⟩
  · rintro ⟨C, hC, hxC, hyC, hzC⟩
    exact ⟨C ∩ W, mem_restr.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨x, Finset.mem_inter.mpr
      ⟨hxC, hx⟩⟩, C, hC, rfl⟩, Finset.mem_inter.mpr ⟨hxC, hx⟩,
      Finset.mem_inter.mpr ⟨hyC, hy⟩, fun h => hzC (Finset.mem_inter.mp h).1⟩

/-- A triplet of the restriction has its first two taxa in the restricting set. -/
private theorem displaysTriplet_restr_mem {H : Finset (Finset α)} {W : Finset α}
    {t : Triplet α} (h : DisplaysTriplet (restr H W) t) : t.x ∈ W ∧ t.y ∈ W := by
  obtain ⟨C, hC, hxC, hyC, -⟩ := h
  obtain ⟨-, D, -, rfl⟩ := mem_restr.mp hC
  exact ⟨(Finset.mem_inter.mp hxC).2, (Finset.mem_inter.mp hyC).2⟩

/-- A triplet with its first two taxa in the restricting set and its outgroup outside it is
displayed by the restriction. -/
private theorem displaysTriplet_restr_of_notMem {S W : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hW : W ⊆ S) {t : Triplet α} (hx : t.x ∈ W) (hy : t.y ∈ W)
    (hz : t.z ∉ W) : DisplaysTriplet (restr H W) t :=
  ⟨W, mem_restr.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨t.x, hx⟩, S, hH.1,
    Finset.inter_eq_right.mpr hW⟩, hx, hy, hz⟩

/-- **Two binary hierarchies on the same ground set that display the same triplets inside a nonempty
subset `W` of it restrict to the same hierarchy on `W`.** -/
private theorem restr_eq_of_triplets {S W : Finset α} {H H' : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hH' : IsBinaryHierarchy S H') (hW : W ⊆ S) (hWne : W.Nonempty)
    (h : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      DisplaysTriplet H ⟨x, y, z⟩ ↔ DisplaysTriplet H' ⟨x, y, z⟩) :
    restr H W = restr H' W := by
  refine eq_of_displaysTriplet_iff (isBinaryHierarchy_restr hH hW hWne)
    (isBinaryHierarchy_restr hH' hW hWne) fun t => ?_
  by_cases hx : t.x ∈ W
  · by_cases hy : t.y ∈ W
    · by_cases hz : t.z ∈ W
      · rw [displaysTriplet_restr (H := H) hx hy hz, displaysTriplet_restr (H := H') hx hy hz]
        exact h _ hx _ hy _ hz
      · exact iff_of_true (displaysTriplet_restr_of_notMem hH hW hx hy hz)
          (displaysTriplet_restr_of_notMem hH' hW hx hy hz)
    · exact iff_of_false (fun hc => hy (displaysTriplet_restr_mem hc).2)
        (fun hc => hy (displaysTriplet_restr_mem hc).2)
  · exact iff_of_false (fun hc => hx (displaysTriplet_restr_mem hc).1)
      (fun hc => hx (displaysTriplet_restr_mem hc).1)

/-- Hierarchies with the same restriction to `W` display the same triplets inside `W`. -/
private theorem triplets_of_restr_eq {W : Finset α} {H H' : Finset (Finset α)}
    (h : restr H W = restr H' W) {x y z : α} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    DisplaysTriplet H ⟨x, y, z⟩ ↔ DisplaysTriplet H' ⟨x, y, z⟩ := by
  rw [← displaysTriplet_restr (H := H) hx hy hz, ← displaysTriplet_restr (H := H') hx hy hz, h]

end Restrict

/-! ### Rooted restrictions as restricted cluster sets -/

section Rooted

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A quartet with the root as its outgroup is a rooted triplet of the cluster set. -/
private theorem displaysQuartet_iff_displaysTriplet (T : UnrootedBinaryTree Y) (ρ : Y)
    (x y z : Y) :
    DisplaysQuartet T x y z ρ ↔ DisplaysTriplet (clusterSet T ρ) ⟨x, y, z⟩ := by
  rw [DisplaysQuartet, ← splitSet_eq_edgeSplits T ρ]
  constructor
  · rintro ⟨A, hA, hx, hy, hz, ha⟩
    simp only [splitSet, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with hA | ⟨C, hC, rfl⟩
    · exact ⟨A, hA, hx, hy, hz⟩
    · exact absurd (by simpa using ha) (notMem_of_mem_clusterSet T ρ hC)
  · rintro ⟨C, hC, hx, hy, hz⟩
    exact ⟨C, Finset.mem_union_left _ hC, hx, hy, hz, notMem_of_mem_clusterSet T ρ hC⟩

/-- A split is a cluster or the complement of one. -/
private theorem mem_edgeSplits_iff (T : UnrootedBinaryTree Y) (ρ : Y) (B : Finset Y) :
    B ∈ edgeSplits T ↔ B ∈ clusterSet T ρ ∨ Bᶜ ∈ clusterSet T ρ := by
  rw [← splitSet_eq_edgeSplits T ρ]
  simp only [splitSet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨C, hC, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hC)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨Bᶜ, h, compl_compl B⟩

/-- Every cluster is a split. -/
private theorem mem_edgeSplits_of_mem_clusterSet {T : UnrootedBinaryTree Y} {ρ : Y}
    {C : Finset Y} (hC : C ∈ clusterSet T ρ) : C ∈ edgeSplits T :=
  (mem_edgeSplits_iff T ρ C).mpr (Or.inl hC)

/-- The complement of a split is a split. -/
private theorem compl_mem_edgeSplits {T : UnrootedBinaryTree Y} {ρ : Y} {B : Finset Y}
    (hB : B ∈ edgeSplits T) : Bᶜ ∈ edgeSplits T := by
  rw [mem_edgeSplits_iff T ρ] at hB ⊢
  rw [compl_compl]
  exact hB.symm

omit [Fintype Y] in
/-- The restriction to no taxa is empty. -/
private theorem restr_empty (H : Finset (Finset Y)) : restr H (∅ : Finset Y) = ∅ := by
  ext C
  simp only [mem_restr, Finset.notMem_empty, iff_false, not_and, not_exists]
  rintro hne D hD
  simp only [Finset.inter_empty]
  exact fun h => hne h.symm

omit [Fintype Y] in
/-- A degenerate triplet `xx|z` is displayed whenever both taxa are present and distinct. -/
private theorem displaysTriplet_self {S : Finset Y} {H : Finset (Finset Y)}
    (hH : IsBinaryHierarchy S H) {x z : Y} (hx : x ∈ S) (hxz : x ≠ z) :
    DisplaysTriplet H ⟨x, x, z⟩ :=
  ⟨{x}, hH.2.2.1 x hx, Finset.mem_singleton_self x, Finset.mem_singleton_self x, by
    simp [Ne.symm hxz]⟩

/-- **Rooted restrictions to `L` agree exactly when the cluster sets have the same restriction to
the taxa of `L` other than `ρ`.** -/
private theorem rootedRestrictionsAgree_iff (ρ : Y) (T T' : UnrootedBinaryTree Y)
    (L : Finset Y) :
    RootedRestrictionsAgree ρ T T' L ↔
      restr (clusterSet T ρ) (L.erase ρ) = restr (clusterSet T' ρ) (L.erase ρ) := by
  have hT := isBinaryHierarchy_clusterSet T ρ
  have hT' := isBinaryHierarchy_clusterSet T' ρ
  have hW : L.erase ρ ⊆ Finset.univ.erase ρ := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩
  constructor
  · intro h
    rcases (L.erase ρ).eq_empty_or_nonempty with he | hne
    · rw [he, restr_empty, restr_empty]
    refine restr_eq_of_triplets hT hT' hW hne fun x hx y hy z hz => ?_
    obtain ⟨hxρ, hxL⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyρ, hyL⟩ := Finset.mem_erase.mp hy
    obtain ⟨hzρ, hzL⟩ := Finset.mem_erase.mp hz
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz
        exact iff_of_false (fun ⟨_, _, _, _, hc⟩ => hc ‹_›) fun ⟨_, _, _, _, hc⟩ => hc ‹_›
      · exact iff_of_true (displaysTriplet_self hT (hW hx) hxz)
          (displaysTriplet_self hT' (hW hx) hxz)
    by_cases hxz : x = z
    · subst hxz
      exact iff_of_false (fun ⟨_, _, hc, _, hc'⟩ => hc' hc) fun ⟨_, _, hc, _, hc'⟩ => hc' hc
    by_cases hyz : y = z
    · subst hyz
      exact iff_of_false (fun ⟨_, _, _, hc, hc'⟩ => hc' hc) fun ⟨_, _, _, hc, hc'⟩ => hc' hc
    rw [← displaysQuartet_iff_displaysTriplet, ← displaysQuartet_iff_displaysTriplet]
    exact h x hxL y hyL z hzL (by simp [hxy, hxz, hyz, hxρ, hyρ, hzρ])
  · intro h a ha b hb c hc hnd
    have hnd' : a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or] at hnd
      tauto
    obtain ⟨haρ, hbρ, hcρ⟩ := hnd'
    rw [displaysQuartet_iff_displaysTriplet, displaysQuartet_iff_displaysTriplet]
    exact triplets_of_restr_eq h (Finset.mem_erase.mpr ⟨haρ, ha⟩)
      (Finset.mem_erase.mpr ⟨hbρ, hb⟩) (Finset.mem_erase.mpr ⟨hcρ, hc⟩)

end Rooted

/-! ### Transferring an agreement forest across one rSPR step -/

section Step

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Rooted restriction agreement is inherited by subsets. -/
private theorem RootedRestrictionsAgree.mono {ρ : Y} {T T' : UnrootedBinaryTree Y}
    {L L' : Finset Y} (h : RootedRestrictionsAgree ρ T T' L) (hL : L' ⊆ L) :
    RootedRestrictionsAgree ρ T T' L' :=
  fun a ha b hb c hc hnd => h a (hL ha) b (hL hb) c (hL hc) hnd

/-- Rooted restriction agreement composes. -/
private theorem RootedRestrictionsAgree.trans' {ρ : Y} {T T₁ T' : UnrootedBinaryTree Y}
    {L : Finset Y} (h : RootedRestrictionsAgree ρ T T₁ L)
    (h' : RootedRestrictionsAgree ρ T₁ T' L) : RootedRestrictionsAgree ρ T T' L :=
  fun a ha b hb c hc hnd => (h a ha b hb c hc hnd).trans (h' a ha b hb c hc hnd)

/-- A split that avoids the root is a cluster. -/
private theorem mem_clusterSet_of_mem_edgeSplits {T : UnrootedBinaryTree Y} {ρ : Y}
    {B : Finset Y} (hB : B ∈ edgeSplits T) (hρ : ρ ∉ B) : B ∈ clusterSet T ρ := by
  rcases (mem_edgeSplits_iff T ρ B).mp hB with h | h
  · exact h
  · exact absurd (by simpa using notMem_of_mem_clusterSet T ρ h) hρ

/-- A separating split survives an rSPR step, for two nonempty sets of taxa that do not straddle the
pruned set. -/
private theorem exists_sep_of_step {ρ : Y} {T T₁ : UnrootedBinaryTree Y} {A : Finset Y}
    (hρA : ρ ∉ A) (hAT : A ∈ edgeSplits T) (hAT₁ : A ∈ edgeSplits T₁)
    (hAρ : RootedRestrictionsAgree ρ T T₁ (insert ρ A))
    (hAc : RootedRestrictionsAgree ρ T T₁ Aᶜ)
    {L L' : Finset Y} (hLA : L ⊆ A ∨ Disjoint L A) (hL'A : L' ⊆ A ∨ Disjoint L' A)
    {B : Finset Y} (hB : B ∈ edgeSplits T₁) (hρB : ρ ∉ B) (hL : L ⊆ B) (hL' : Disjoint L' B)
    (hLne : L.Nonempty) (hL'ne : L'.Nonempty) :
    ∃ B' ∈ edgeSplits T, L ⊆ B' ∧ Disjoint L' B' := by
  have hBcl : B ∈ clusterSet T₁ ρ := mem_clusterSet_of_mem_edgeSplits hB hρB
  have hρL : ρ ∉ L := fun h => hρB (hL h)
  rcases hLA with hLA | hLA
  · rcases hL'A with hL'A | hL'A
    · -- both inside the pruned set: the separating cluster lies inside it
      have hres : restr (clusterSet T ρ) A = restr (clusterSet T₁ ρ) A := by
        have h := (rootedRestrictionsAgree_iff ρ T T₁ (insert ρ A)).mp hAρ
        rwa [Finset.erase_insert hρA] at h
      have hAcl : A ∈ clusterSet T₁ ρ := mem_clusterSet_of_mem_edgeSplits hAT₁ hρA
      have hBA : B ⊆ A := by
        rcases (isBinaryHierarchy_clusterSet T₁ ρ).2.2.2.1 B hBcl A hAcl with h | h | h
        · exact h
        · obtain ⟨z, hz⟩ := hL'ne
          exact absurd (h (hL'A hz)) (Finset.disjoint_left.mp hL' hz)
        · obtain ⟨z, hz⟩ := hLne
          exact absurd (hLA hz) (Finset.disjoint_left.mp h (hL hz))
      have hmem : B ∈ restr (clusterSet T ρ) A := by
        rw [hres]
        exact mem_restr.mpr ⟨(hLne.mono hL).ne_empty, B, hBcl, Finset.inter_eq_left.mpr hBA⟩
      obtain ⟨-, D, hD, hDA⟩ := mem_restr.mp hmem
      refine ⟨D, mem_edgeSplits_of_mem_clusterSet hD, hL.trans (hDA ▸ Finset.inter_subset_left),
        Finset.disjoint_left.mpr fun z hz hzD => ?_⟩
      have : z ∈ B := hDA ▸ Finset.mem_inter.mpr ⟨hzD, hL'A hz⟩
      exact Finset.disjoint_left.mp hL' hz this
    · exact ⟨A, hAT, hLA, hL'A⟩
  · rcases hL'A with hL'A | hL'A
    · exact ⟨Aᶜ, compl_mem_edgeSplits (ρ := ρ) hAT, fun z hz =>
        Finset.mem_compl.mpr (Finset.disjoint_left.mp hLA hz),
        Finset.disjoint_left.mpr fun z hz hzc => (Finset.mem_compl.mp hzc) (hL'A hz)⟩
    · -- both outside the pruned set: use the restriction to the complement
      have hres : restr (clusterSet T ρ) (Aᶜ.erase ρ) = restr (clusterSet T₁ ρ) (Aᶜ.erase ρ) :=
        (rootedRestrictionsAgree_iff ρ T T₁ Aᶜ).mp hAc
      set W : Finset Y := Aᶜ.erase ρ with hWdef
      have hLW : L ⊆ B ∩ W := by
        intro z hz
        exact Finset.mem_inter.mpr ⟨hL hz, Finset.mem_erase.mpr
          ⟨fun h => hρL (h ▸ hz), Finset.mem_compl.mpr (Finset.disjoint_left.mp hLA hz)⟩⟩
      have hmem : B ∩ W ∈ restr (clusterSet T ρ) W := by
        rw [hres]
        exact mem_restr.mpr ⟨(hLne.mono hLW).ne_empty, B, hBcl, rfl⟩
      obtain ⟨-, D, hD, hDW⟩ := mem_restr.mp hmem
      refine ⟨D, mem_edgeSplits_of_mem_clusterSet hD, hLW.trans (hDW ▸ Finset.inter_subset_left),
        Finset.disjoint_left.mpr fun z hz hzD => ?_⟩
      have hzW : z ∈ W := Finset.mem_erase.mpr
        ⟨fun h => notMem_of_mem_clusterSet T ρ hD (h ▸ hzD),
          Finset.mem_compl.mpr (Finset.disjoint_left.mp hL'A hz)⟩
      have : z ∈ B ∩ W := hDW ▸ Finset.mem_inter.mpr ⟨hzD, hzW⟩
      exact Finset.disjoint_left.mp hL' hz (Finset.mem_inter.mp this).1

/-- Vertex-disjointness survives an rSPR step, for taxa that do not straddle the pruned set. -/
private theorem disjoint_spanVerts_of_step {ρ : Y} {T T₁ : UnrootedBinaryTree Y} {A : Finset Y}
    (hρA : ρ ∉ A) (hAT : A ∈ edgeSplits T) (hAT₁ : A ∈ edgeSplits T₁)
    (hAρ : RootedRestrictionsAgree ρ T T₁ (insert ρ A))
    (hAc : RootedRestrictionsAgree ρ T T₁ Aᶜ)
    {L L' : Finset Y} (hLne : L.Nonempty) (hL'ne : L'.Nonempty)
    (hLA : L ⊆ A ∨ Disjoint L A) (hL'A : L' ⊆ A ∨ Disjoint L' A)
    (hsep : Disjoint (spanVerts T₁ L) (spanVerts T₁ L')) :
    Disjoint (spanVerts T L) (spanVerts T L') := by
  obtain ⟨B, hB, hLB, hL'B⟩ := exists_split_of_disjoint_spanVerts T₁ hLne hL'ne hsep
  by_cases hρB : ρ ∈ B
  · have hBc : Bᶜ ∈ edgeSplits T₁ := compl_mem_edgeSplits (ρ := ρ) hB
    have hρBc : ρ ∉ Bᶜ := by simpa using hρB
    have hL'Bc : L' ⊆ Bᶜ := fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hL'B hz)
    have hLBc : Disjoint L Bᶜ :=
      Finset.disjoint_left.mpr fun z hz hzc => (Finset.mem_compl.mp hzc) (hLB hz)
    obtain ⟨B', hB', h1, h2⟩ := exists_sep_of_step hρA hAT hAT₁ hAρ hAc hL'A hLA hBc hρBc
      hL'Bc hLBc hL'ne hLne
    exact (disjoint_spanVerts_of_split T hB' h1 h2).symm
  · obtain ⟨B', hB', h1, h2⟩ := exists_sep_of_step hρA hAT hAT₁ hAρ hAc hLA hL'A hB hρB
      hLB hL'B hLne hL'ne
    exact disjoint_spanVerts_of_split T hB' h1 h2

end Step

/-! ### Agreement forests as partitions -/

section Forests

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Splitting one part of a partition in two. -/
private def refineAt (F : Finpartition (Finset.univ : Finset Y)) (L₀ A : Finset Y) :
    Finset (Finset Y) :=
  insert (L₀ ∩ A) (insert (L₀ \ A) (F.parts.erase L₀))

/-- The parts after splitting one part in two. -/
private theorem mem_refineAt {F : Finpartition (Finset.univ : Finset Y)} {L₀ A M : Finset Y} :
    M ∈ refineAt F L₀ A ↔ M = L₀ ∩ A ∨ M = L₀ \ A ∨ (M ∈ F.parts ∧ M ≠ L₀) := by
  simp [refineAt, Finset.mem_erase, and_comm]

/-- Every part after the split lies inside a part before it. -/
private theorem refineAt_le {F : Finpartition (Finset.univ : Finset Y)} {L₀ A M : Finset Y}
    (hL₀ : L₀ ∈ F.parts) (hM : M ∈ refineAt F L₀ A) : ∃ L ∈ F.parts, M ⊆ L := by
  rcases mem_refineAt.mp hM with rfl | rfl | ⟨hM, -⟩
  · exact ⟨L₀, hL₀, Finset.inter_subset_left⟩
  · exact ⟨L₀, hL₀, Finset.sdiff_subset⟩
  · exact ⟨M, hM, le_rfl⟩

/-- Splitting one part in two gives a partition. -/
private def refinedPartition (F : Finpartition (Finset.univ : Finset Y)) {L₀ A : Finset Y}
    (hL₀ : L₀ ∈ F.parts) (h1 : (L₀ ∩ A).Nonempty) (h2 : (L₀ \ A).Nonempty) :
    Finpartition (Finset.univ : Finset Y) where
  parts := refineAt F L₀ A
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro M hM N hN hMN
    simp only [Finset.mem_coe, mem_refineAt] at hM hN
    have key : ∀ {P Q : Finset Y}, P ∈ F.parts → P ≠ L₀ → (Q = L₀ ∩ A ∨ Q = L₀ \ A) →
        Disjoint (id P) (id Q) := by
      rintro P Q hP hPL₀ (rfl | rfl)
      · exact (F.disjoint hP hL₀ hPL₀).mono_right Finset.inter_subset_left
      · exact (F.disjoint hP hL₀ hPL₀).mono_right Finset.sdiff_subset
    rcases hM with rfl | rfl | ⟨hMp, hML₀⟩ <;> rcases hN with rfl | rfl | ⟨hNp, hNL₀⟩
    · exact absurd rfl hMN
    · exact Finset.disjoint_left.mpr fun z hz hz' =>
        (Finset.mem_sdiff.mp hz').2 (Finset.mem_inter.mp hz).2
    · exact (key hNp hNL₀ (Or.inl rfl)).symm
    · exact Finset.disjoint_left.mpr fun z hz hz' =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hz').2
    · exact absurd rfl hMN
    · exact (key hNp hNL₀ (Or.inr rfl)).symm
    · exact key hMp hML₀ (Or.inl rfl)
    · exact key hMp hML₀ (Or.inr rfl)
    · exact F.disjoint hMp hNp hMN
  sup_parts := by
    have hunion : (L₀ ∩ A) ∪ (L₀ \ A) = L₀ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have h3 : id (L₀ ∩ A) ⊔ id (L₀ \ A) = id L₀ := by
      simp only [id_eq]
      exact hunion
    rw [refineAt, Finset.sup_insert, Finset.sup_insert, ← sup_assoc, h3, ← Finset.sup_insert,
      Finset.insert_erase hL₀]
    exact F.sup_parts
  bot_notMem := by
    simp only [refineAt, Finset.mem_insert, Finset.mem_erase]
    rintro (h | h | ⟨-, h⟩)
    · exact h1.ne_empty h.symm
    · exact h2.ne_empty h.symm
    · exact F.bot_notMem h

/-- Splitting one part in two adds exactly one part. -/
private theorem card_refineAt {F : Finpartition (Finset.univ : Finset Y)} {L₀ A : Finset Y}
    (hL₀ : L₀ ∈ F.parts) (h1 : (L₀ ∩ A).Nonempty) (h2 : (L₀ \ A).Nonempty) :
    (refineAt F L₀ A).card = F.parts.card + 1 := by
  have hdisj : Disjoint (L₀ ∩ A) (L₀ \ A) :=
    Finset.disjoint_left.mpr fun z hz hz' =>
      (Finset.mem_sdiff.mp hz').2 (Finset.mem_inter.mp hz).2
  have hsub : ∀ {M : Finset Y}, M ∈ F.parts → M ≠ L₀ → Disjoint M L₀ := fun hM hML₀ =>
    F.disjoint hM hL₀ hML₀
  have hne₂ : L₀ \ A ∉ F.parts.erase L₀ := by
    intro h
    obtain ⟨z, hz⟩ := h2
    exact Finset.disjoint_left.mp (hsub (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1) hz
      (Finset.mem_sdiff.mp hz).1
  have hne₁ : L₀ ∩ A ∉ insert (L₀ \ A) (F.parts.erase L₀) := by
    intro h
    obtain ⟨z, hz⟩ := h1
    rcases Finset.mem_insert.mp h with he | he
    · exact Finset.disjoint_left.mp hdisj hz (he ▸ hz)
    · exact Finset.disjoint_left.mp
        (hsub (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1) hz
        (Finset.mem_inter.mp hz).1
  rw [refineAt, Finset.card_insert_of_notMem hne₁, Finset.card_insert_of_notMem hne₂,
    Finset.card_erase_of_mem hL₀]
  have : 1 ≤ F.parts.card := Finset.card_pos.mpr ⟨L₀, hL₀⟩
  omega

end Forests

/-! ### The maximum agreement forest number is at most the rSPR distance -/

section DirectionA

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- At most one part of an agreement forest meets the pruned set without lying inside it. -/
private theorem straddle_unique {ρ : Y} {T₁ T' : UnrootedBinaryTree Y} {A : Finset Y}
    (hAT₁ : A ∈ edgeSplits T₁) {F : Finpartition (Finset.univ : Finset Y)}
    (hF : IsRootedAgreementForest ρ T₁ T' F) {L L' : Finset Y} (hL : L ∈ F.parts)
    (hL' : L' ∈ F.parts) (h1 : (L ∩ A).Nonempty) (h2 : (L \ A).Nonempty)
    (h1' : (L' ∩ A).Nonempty) (h2' : (L' \ A).Nonempty) : L = L' := by
  by_contra hne
  obtain ⟨B, hB, hLB, hL'B⟩ := exists_split_of_disjoint_spanVerts T₁ (h1.mono
    Finset.inter_subset_left) (h1'.mono Finset.inter_subset_left) (hF.2 L hL L' hL' hne).1
  have hAB : ¬ Disjoint A B := by
    obtain ⟨z, hz⟩ := h1
    exact fun h => Finset.disjoint_left.mp h (Finset.mem_inter.mp hz).2
      (hLB (Finset.mem_inter.mp hz).1)
  have hAcB : ¬ Disjoint Aᶜ B := by
    obtain ⟨z, hz⟩ := h2
    exact fun h => Finset.disjoint_left.mp h
      (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2) (hLB (Finset.mem_sdiff.mp hz).1)
  have hABc : ¬ Disjoint A Bᶜ := by
    obtain ⟨z, hz⟩ := h1'
    exact fun h => Finset.disjoint_left.mp h (Finset.mem_inter.mp hz).2
      (Finset.mem_compl.mpr fun hzB => Finset.disjoint_left.mp hL'B
        (Finset.mem_inter.mp hz).1 hzB)
  have hAcBc : ¬ Disjoint Aᶜ Bᶜ := by
    obtain ⟨z, hz⟩ := h2'
    exact fun h => Finset.disjoint_left.mp h
      (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2)
      (Finset.mem_compl.mpr fun hzB => Finset.disjoint_left.mp hL'B
        (Finset.mem_sdiff.mp hz).1 hzB)
  rcases compatible_of_mem_edgeSplits hAT₁ hB with h | h | h | h
  · exact hAB h
  · exact hABc h
  · exact hAcB h
  · exact hAcBc h

/-- The partition into singletons is a rooted agreement forest. -/
private theorem isRootedAgreementForest_bot (ρ : Y) (T T' : UnrootedBinaryTree Y) :
    IsRootedAgreementForest ρ T T' (⊥ : Finpartition (Finset.univ : Finset Y)) := by
  refine ⟨fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL
    intro a ha b hb c hc hnd
    rw [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    simp at hnd
  · obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL
    obtain ⟨y, -, rfl⟩ := Finpartition.mem_bot_iff.1 hL'
    have hxy : x ≠ y := fun h => hne (h ▸ rfl)
    simp only [spanVerts_singleton, Set.disjoint_singleton]
    exact ⟨fun h => hxy (T.label.injective (Subtype.ext h)),
      fun h => hxy (T'.label.injective (Subtype.ext h))⟩

/-- The set whose infimum defines the maximum agreement forest number is nonempty. -/
private theorem rootedMafNumber_mem (ρ : Y) (T T' : UnrootedBinaryTree Y) :
    ∃ F : Finpartition (Finset.univ : Finset Y), IsRootedAgreementForest ρ T T' F ∧
      F.parts.card = rootedMafNumber ρ T T' + 1 := by
  have hcard : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨ρ⟩
  have hne : {k | ∃ F : Finpartition (Finset.univ : Finset Y),
      IsRootedAgreementForest ρ T T' F ∧ F.parts.card = k + 1}.Nonempty := by
    refine ⟨Fintype.card Y - 1, ⊥, isRootedAgreementForest_bot ρ T T', ?_⟩
    rw [Finpartition.card_bot, Finset.card_univ]
    omega
  exact Nat.sInf_mem hne

/-- An agreement forest bounds the maximum agreement forest number. -/
private theorem rootedMafNumber_le_of_af {ρ : Y} {T T' : UnrootedBinaryTree Y}
    {F : Finpartition (Finset.univ : Finset Y)} (hF : IsRootedAgreementForest ρ T T' F) :
    rootedMafNumber ρ T T' + 1 ≤ F.parts.card := by
  have huniv : (Finset.univ : Finset Y).Nonempty := ⟨ρ, Finset.mem_univ ρ⟩
  have hpos : 0 < F.parts.card :=
    Finset.card_pos.mpr (F.parts_nonempty (by simpa using huniv.ne_empty))
  have : rootedMafNumber ρ T T' ≤ F.parts.card - 1 :=
    Nat.sInf_le ⟨F, hF, by omega⟩
  omega

/-- A refinement of an agreement forest for `T₁` and `T'` whose parts do not straddle the
pruned set is an agreement forest for `T` and `T'`, provided that new parts from the same old part
span disjoint subtrees of `T` and of `T'`. The last condition is needed: let the three trees be
equal, with the cherries `ρ, x`, `a, b` and `c, d`, prune `{x}` and refine the forest with one part
to `{x}`, `{ρ}`, `{a, c}`, `{b, d}`. No part straddles `{x}`, but the last two span subtrees that
meet. -/
private theorem isAF_of_refine {ρ : Y} {T T₁ T' : UnrootedBinaryTree Y} {A : Finset Y}
    (hρA : ρ ∉ A) (hAT : A ∈ edgeSplits T) (hAT₁ : A ∈ edgeSplits T₁)
    (hAc : RootedRestrictionsAgree ρ T T₁ Aᶜ)
    (hAρ : RootedRestrictionsAgree ρ T T₁ (insert ρ A))
    {F G : Finpartition (Finset.univ : Finset Y)} (hF : IsRootedAgreementForest ρ T₁ T' F)
    (hle : ∀ M ∈ G.parts, ∃ L ∈ F.parts, M ⊆ L)
    (hsplit : ∀ M ∈ G.parts, M ⊆ A ∨ Disjoint M A)
    (hsame : ∀ M ∈ G.parts, ∀ N ∈ G.parts, M ≠ N →
      (∃ L ∈ F.parts, ∃ L' ∈ F.parts, L ≠ L' ∧ M ⊆ L ∧ N ⊆ L') ∨
        (Disjoint (spanVerts T M) (spanVerts T N) ∧
          Disjoint (spanVerts T' M) (spanVerts T' N))) :
    IsRootedAgreementForest ρ T T' G := by
  have hGne : ∀ M ∈ G.parts, M.Nonempty := by
    intro M hM
    rcases M.eq_empty_or_nonempty with rfl | h
    · exact absurd hM (by simp)
    · exact h
  refine ⟨fun M hM => ?_, fun M hM N hN hMN => ?_⟩
  · obtain ⟨L, hL, hML⟩ := hle M hM
    refine RootedRestrictionsAgree.trans' ?_ ((hF.1 L hL).mono hML)
    rcases hsplit M hM with h | h
    · exact hAρ.mono (h.trans (Finset.subset_insert ρ A))
    · exact hAc.mono fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hz)
  · rcases hsame M hM N hN hMN with ⟨L, hL, L', hL', hLL', hML, hNL'⟩ | h
    · obtain ⟨hT₁, hT'⟩ := hF.2 L hL L' hL' hLL'
      exact ⟨disjoint_spanVerts_of_step hρA hAT hAT₁ hAρ hAc (hGne M hM) (hGne N hN)
          (hsplit M hM) (hsplit N hN)
          (hT₁.mono (spanVerts_mono T₁ hML) (spanVerts_mono T₁ hNL')),
        hT'.mono (spanVerts_mono T' hML) (spanVerts_mono T' hNL')⟩
    · exact h

/-- Both halves of a part split along the pruned set span disjoint subtrees of `T'`. -/
private theorem disjoint_spanVerts_inter_sdiff {ρ : Y} {T₁ T' : UnrootedBinaryTree Y}
    {A : Finset Y} (hρA : ρ ∉ A) (hAT₁ : A ∈ edgeSplits T₁) {L₀ : Finset Y}
    (hagree : RootedRestrictionsAgree ρ T₁ T' L₀) (h1 : (L₀ ∩ A).Nonempty) :
    Disjoint (spanVerts T' (L₀ ∩ A)) (spanVerts T' (L₀ \ A)) := by
  set W : Finset Y := L₀.erase ρ with hW
  have hAW : A ∩ W = L₀ ∩ A := by
    ext z
    simp only [hW, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hzA, -, hzL⟩; exact ⟨hzL, hzA⟩
    · rintro ⟨hzL, hzA⟩; exact ⟨hzA, fun h => hρA (h ▸ hzA), hzL⟩
  have hres := (rootedRestrictionsAgree_iff ρ T₁ T' L₀).mp hagree
  have hmem : A ∩ W ∈ restr (clusterSet T' ρ) W := by
    rw [← hres]
    exact mem_restr.mpr ⟨by rw [hAW]; exact h1.ne_empty, A,
      mem_clusterSet_of_mem_edgeSplits hAT₁ hρA, rfl⟩
  obtain ⟨-, D, hD, hDW⟩ := mem_restr.mp hmem
  refine disjoint_spanVerts_of_split T' (mem_edgeSplits_of_mem_clusterSet hD) ?_ ?_
  · rw [← hAW, ← hDW]
    exact Finset.inter_subset_left
  · refine Finset.disjoint_left.mpr fun z hz hzD => ?_
    have hzW : z ∈ W := Finset.mem_erase.mpr
      ⟨fun h => notMem_of_mem_clusterSet T' ρ hD (h ▸ hzD), (Finset.mem_sdiff.mp hz).1⟩
    have : z ∈ A ∩ W := hDW ▸ Finset.mem_inter.mpr ⟨hzD, hzW⟩
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp this).1

/-- **One rSPR operation raises the maximum agreement forest number by at most one.** -/
private theorem rootedMafNumber_le_of_step {ρ : Y} {T T₁ T' : UnrootedBinaryTree Y}
    (hstep : IsRSPRStep ρ T T₁) :
    rootedMafNumber ρ T T' ≤ rootedMafNumber ρ T₁ T' + 1 := by
  obtain ⟨A, hρA, hAT, hAT₁, hAc, hAρ⟩ := hstep
  obtain ⟨F, hF, hcard⟩ := rootedMafNumber_mem ρ T₁ T'
  -- parts that neither lie inside `A` nor avoid it
  by_cases hstr : ∃ L₀ ∈ F.parts, (L₀ ∩ A).Nonempty ∧ (L₀ \ A).Nonempty
  · obtain ⟨L₀, hL₀, h1, h2⟩ := hstr
    have hsplit : ∀ M ∈ refineAt F L₀ A, M ⊆ A ∨ Disjoint M A := by
      intro M hM
      rcases mem_refineAt.mp hM with rfl | rfl | ⟨hMp, hML₀⟩
      · exact Or.inl Finset.inter_subset_right
      · exact Or.inr (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2)
      · rcases (M ∩ A).eq_empty_or_nonempty with he | hne₁
        · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr he)
        rcases (M \ A).eq_empty_or_nonempty with he | hne₂
        · exact Or.inl (Finset.sdiff_eq_empty_iff_subset.mp he)
        exact absurd (straddle_unique hAT₁ hF hMp hL₀ hne₁ hne₂ h1 h2) hML₀
    have hbound : rootedMafNumber ρ T T' + 1 ≤ (refinedPartition F hL₀ h1 h2).parts.card := by
      refine rootedMafNumber_le_of_af (F := refinedPartition F hL₀ h1 h2) ?_
      refine isAF_of_refine hρA hAT hAT₁ hAc hAρ hF (fun M hM => refineAt_le hL₀ hM) hsplit ?_
      intro M hM N hN hMN
      have hpair : Disjoint (spanVerts T (L₀ ∩ A)) (spanVerts T (L₀ \ A)) ∧
          Disjoint (spanVerts T' (L₀ ∩ A)) (spanVerts T' (L₀ \ A)) :=
        ⟨disjoint_spanVerts_of_split T hAT Finset.inter_subset_right
            (Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2),
          disjoint_spanVerts_inter_sdiff hρA hAT₁ (hF.1 L₀ hL₀) h1⟩
      rcases mem_refineAt.mp hM with hm | hm | ⟨hMp, hML₀⟩
      · rcases mem_refineAt.mp hN with hn | hn | ⟨hNp, hNL₀⟩
        · exact absurd (hm.trans hn.symm) hMN
        · subst hm; subst hn; exact Or.inr hpair
        · exact Or.inl ⟨L₀, hL₀, N, hNp, Ne.symm hNL₀, hm ▸ Finset.inter_subset_left, le_rfl⟩
      · rcases mem_refineAt.mp hN with hn | hn | ⟨hNp, hNL₀⟩
        · subst hm; subst hn; exact Or.inr ⟨hpair.1.symm, hpair.2.symm⟩
        · exact absurd (hm.trans hn.symm) hMN
        · exact Or.inl ⟨L₀, hL₀, N, hNp, Ne.symm hNL₀, hm ▸ Finset.sdiff_subset, le_rfl⟩
      · rcases mem_refineAt.mp hN with hn | hn | ⟨hNp, hNL₀⟩
        · exact Or.inl ⟨M, hMp, L₀, hL₀, hML₀, le_rfl, hn ▸ Finset.inter_subset_left⟩
        · exact Or.inl ⟨M, hMp, L₀, hL₀, hML₀, le_rfl, hn ▸ Finset.sdiff_subset⟩
        · exact Or.inl ⟨M, hMp, N, hNp, hMN, le_rfl, le_rfl⟩
    rw [show (refinedPartition F hL₀ h1 h2).parts = refineAt F L₀ A from rfl,
      card_refineAt hL₀ h1 h2, hcard] at hbound
    omega
  · simp only [not_exists, not_and, Finset.not_nonempty_iff_eq_empty] at hstr
    have hsplit : ∀ M ∈ F.parts, M ⊆ A ∨ Disjoint M A := by
      intro M hM
      rcases (M ∩ A).eq_empty_or_nonempty with he | hne₁
      · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr he)
      · exact Or.inl (Finset.sdiff_eq_empty_iff_subset.mp (hstr M hM hne₁))
    have hbound : rootedMafNumber ρ T T' + 1 ≤ F.parts.card := by
      refine rootedMafNumber_le_of_af (F := F) ?_
      refine isAF_of_refine hρA hAT hAT₁ hAc hAρ hF (fun M hM => ⟨M, hM, le_rfl⟩) hsplit ?_
      intro M hM N hN hMN
      exact Or.inl ⟨M, hM, N, hN, hMN, le_rfl, le_rfl⟩
    rw [hcard] at hbound
    omega

/-- Isomorphic trees have the same splits. -/
private theorem edgeSplits_eq_of_iso {T T' : UnrootedBinaryTree Y} (ρ : Y) (h : T.Iso T') :
    edgeSplits T = edgeSplits T' := by
  rw [← splitSet_eq_edgeSplits T ρ, ← splitSet_eq_edgeSplits T' ρ, splitSet, splitSet,
    clusterSet_eq_of_iso h ρ]

/-- Isomorphic trees have the same rooted restrictions. -/
private theorem rootedRestrictionsAgree_of_iso {T T' : UnrootedBinaryTree Y} (ρ : Y)
    (h : T.Iso T') (L : Finset Y) : RootedRestrictionsAgree ρ T T' L := by
  intro a _ b _ c _ _
  rw [DisplaysQuartet, DisplaysQuartet, edgeSplits_eq_of_iso ρ h]

/-- Isomorphic trees have maximum agreement forest number zero. -/
private theorem rootedMafNumber_eq_zero_of_iso {ρ : Y} {T T' : UnrootedBinaryTree Y}
    (h : T.Iso T') : rootedMafNumber ρ T T' = 0 := by
  have huniv : (Finset.univ : Finset Y).Nonempty := ⟨ρ, Finset.mem_univ ρ⟩
  have hne : (Finset.univ : Finset Y) ≠ ⊥ := by simpa using huniv.ne_empty
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Finpartition.indiscrete hne, ⟨?_, ?_⟩, ?_⟩)
  · intro L _
    exact rootedRestrictionsAgree_of_iso ρ h L
  · intro L hL L' hL' hLL'
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hL hL'
    exact absurd (hL.trans hL'.symm) hLL'
  · simp

/-- **The maximum agreement forest number is at most the number of rSPR operations needed.** -/
private theorem rootedMafNumber_le_of_reach {ρ : Y} :
    ∀ (k : ℕ) {T T' : UnrootedBinaryTree Y}, RSPRReachIn ρ k T T' →
      rootedMafNumber ρ T T' ≤ k := by
  intro k
  induction k with
  | zero =>
    rintro T T' ⟨f, hf0, hlast, _⟩
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, hf0] at hlast
    exact le_of_eq (rootedMafNumber_eq_zero_of_iso hlast)
  | succ k ih =>
    rintro T T' ⟨f, hf0, hlast, hstep⟩
    have h0 : IsRSPRStep ρ T (f 1) := by
      have := hstep 0
      rwa [show ((0 : Fin (k + 1)).castSucc) = (0 : Fin (k + 2)) from rfl,
        show ((0 : Fin (k + 1)).succ) = (1 : Fin (k + 2)) from rfl, hf0] at this
    have hreach : RSPRReachIn ρ k (f 1) T' := by
      refine ⟨fun i => f i.succ, rfl, ?_, fun i => ?_⟩
      · change (f (Fin.last k).succ).Iso T'
        rwa [Fin.succ_last]
      · have := hstep i.succ
        rwa [← Fin.succ_castSucc] at this
    have := ih hreach
    have hstepbound := rootedMafNumber_le_of_step (T' := T') h0
    omega

end DirectionA

/-! ### The most recent common ancestor of a set of taxa -/

section Mrca

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A smallest cluster containing a nonempty set of taxa away from the root. -/
private theorem exists_min_cluster (ρ : Y) (T : UnrootedBinaryTree Y) {L : Finset Y}
    (hne : L.Nonempty) (hρ : ρ ∉ L) :
    ∃ M ∈ clusterSet T ρ, L ⊆ M ∧ ∀ C ∈ clusterSet T ρ, L ⊆ C → M ⊆ C := by
  classical
  have hS : (Finset.univ.erase ρ : Finset Y) ∈ clusterSet T ρ :=
    (isBinaryHierarchy_clusterSet T ρ).1
  have hLS : L ⊆ Finset.univ.erase ρ := fun z hz =>
    Finset.mem_erase.mpr ⟨fun h => hρ (h ▸ hz), Finset.mem_univ z⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image ((clusterSet T ρ).filter (L ⊆ ·))
    Finset.card ⟨_, Finset.mem_filter.mpr ⟨hS, hLS⟩⟩
  obtain ⟨hMcl, hLM⟩ := Finset.mem_filter.mp hM
  refine ⟨M, hMcl, hLM, fun C hC hLC => ?_⟩
  have hcard := hmin C (Finset.mem_filter.mpr ⟨hC, hLC⟩)
  rcases (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 M hMcl C hC with h | h | h
  · exact h
  · exact le_of_eq (Finset.eq_of_subset_of_card_le h hcard).symm
  · obtain ⟨z, hz⟩ := hne
    exact absurd (hLC hz) (Finset.disjoint_left.mp h (hLM hz))

/-- The intersection of all clusters containing `L`: the smallest such cluster for nonempty `L`
away from the root, and everything if `L` contains the root. -/
private noncomputable def mrca (ρ : Y) (T : UnrootedBinaryTree Y) (L : Finset Y) : Finset Y :=
  ((clusterSet T ρ).filter (L ⊆ ·)).inf id

/-- The defining property of `mrca` for a nonempty set away from the root. -/
private theorem mrca_spec {ρ : Y} {T : UnrootedBinaryTree Y} {L : Finset Y} (hne : L.Nonempty)
    (hρ : ρ ∉ L) : mrca ρ T L ∈ clusterSet T ρ ∧ L ⊆ mrca ρ T L ∧
      ∀ C ∈ clusterSet T ρ, L ⊆ C → mrca ρ T L ⊆ C := by
  obtain ⟨M, hMcl, hLM, hmin⟩ := exists_min_cluster ρ T hne hρ
  have hM : mrca ρ T L = M := by
    refine le_antisymm (Finset.inf_le (Finset.mem_filter.mpr ⟨hMcl, hLM⟩)) ?_
    refine Finset.le_inf fun C hC => ?_
    exact hmin C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
  rw [hM]
  exact ⟨hMcl, hLM, hmin⟩

/-- `mrca` is everything when the set contains the root. -/
private theorem mrca_of_mem {ρ : Y} {T : UnrootedBinaryTree Y} {L : Finset Y} (hρ : ρ ∈ L) :
    mrca ρ T L = Finset.univ := by
  have : (clusterSet T ρ).filter (L ⊆ ·) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
    exact notMem_of_mem_clusterSet T ρ (Finset.mem_filter.mp hC).1
      ((Finset.mem_filter.mp hC).2 hρ)
  rw [mrca, this]
  simp

/-- `L` is contained in its `mrca`. -/
private theorem subset_mrca {ρ : Y} {T : UnrootedBinaryTree Y} {L : Finset Y} :
    L ⊆ mrca ρ T L := by
  by_cases hρ : ρ ∈ L
  · rw [mrca_of_mem hρ]; exact Finset.subset_univ L
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (mrca_spec hne hρ).2.1

/-- **Vertex-disjoint spanning subtrees, through most recent common ancestors.** -/
private theorem disjoint_spanVerts_iff_mrca {ρ : Y} {T : UnrootedBinaryTree Y}
    {L L' : Finset Y} (hne : L.Nonempty) (hne' : L'.Nonempty) :
    Disjoint (spanVerts T L) (spanVerts T L') ↔
      Disjoint (mrca ρ T L) L' ∨ Disjoint (mrca ρ T L') L := by
  constructor
  · intro hdisj
    obtain ⟨B, hB, hLB, hL'B⟩ := exists_split_of_disjoint_spanVerts T hne hne' hdisj
    by_cases hρB : ρ ∈ B
    · right
      have hρL' : ρ ∉ L' := fun h => Finset.disjoint_left.mp hL'B h hρB
      have hBc : Bᶜ ∈ clusterSet T ρ :=
        mem_clusterSet_of_mem_edgeSplits (compl_mem_edgeSplits (ρ := ρ) hB) (by simpa using hρB)
      have hsub := (mrca_spec (T := T) hne' hρL').2.2 Bᶜ hBc
        (fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hL'B hz))
      exact Finset.disjoint_left.mpr fun z hz hzL =>
        (Finset.mem_compl.mp (hsub hz)) (hLB hzL)
    · left
      have hρL : ρ ∉ L := fun h => hρB (hLB h)
      have hBcl : B ∈ clusterSet T ρ := mem_clusterSet_of_mem_edgeSplits hB hρB
      have hsub := (mrca_spec (T := T) hne hρL).2.2 B hBcl hLB
      exact Finset.disjoint_left.mpr fun z hz hzL' =>
        Finset.disjoint_left.mp hL'B hzL' (hsub hz)
  · rintro (h | h)
    · have hρL : ρ ∉ L := by
        intro hc
        obtain ⟨z, hz⟩ := hne'
        exact Finset.disjoint_left.mp h (by rw [mrca_of_mem hc]; exact Finset.mem_univ _) hz
      exact disjoint_spanVerts_of_split T
        (mem_edgeSplits_of_mem_clusterSet (mrca_spec hne hρL).1) (mrca_spec hne hρL).2.1 h.symm
    · have hρL' : ρ ∉ L' := by
        intro hc
        obtain ⟨z, hz⟩ := hne
        exact Finset.disjoint_left.mp h (by rw [mrca_of_mem hc]; exact Finset.mem_univ _) hz
      exact (disjoint_spanVerts_of_split T
        (mem_edgeSplits_of_mem_clusterSet (mrca_spec hne' hρL').1)
        (mrca_spec hne' hρL').2.1 h.symm).symm

end Mrca

/-! ### A part that one edge prunes -/

section Prunable

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Parts of an agreement forest are nonempty. -/
private theorem part_nonempty {F : Finpartition (Finset.univ : Finset Y)} {L : Finset Y}
    (hL : L ∈ F.parts) : L.Nonempty := by
  rcases L.eq_empty_or_nonempty with rfl | h
  · exact absurd hL (by simp)
  · exact h

/-- Distinct parts of an agreement forest are separated by their ancestors. -/
private theorem disjoint_mrca_of_parts {ρ : Y} {T T' : UnrootedBinaryTree Y}
    {F : Finpartition (Finset.univ : Finset Y)} (hF : IsRootedAgreementForest ρ T T' F)
    {L L' : Finset Y} (hL : L ∈ F.parts) (hL' : L' ∈ F.parts) (hne : L ≠ L') :
    Disjoint (mrca ρ T L) L' ∨ Disjoint (mrca ρ T L') L :=
  (disjoint_spanVerts_iff_mrca (part_nonempty hL) (part_nonempty hL')).mp (hF.2 L hL L' hL' hne).1

/-- The ancestor of a part other than the root's avoids the root's part. -/
private theorem disjoint_mrca_root {ρ : Y} {T T' : UnrootedBinaryTree Y}
    {F : Finpartition (Finset.univ : Finset Y)} (hF : IsRootedAgreementForest ρ T T' F)
    {L Pρ : Finset Y} (hL : L ∈ F.parts) (hPρ : Pρ ∈ F.parts) (hρ : ρ ∈ Pρ) (hne : L ≠ Pρ) :
    Disjoint (mrca ρ T L) Pρ := by
  rcases disjoint_mrca_of_parts hF hL hPρ hne with h | h
  · exact h
  · rw [mrca_of_mem hρ] at h
    exact absurd (Finset.univ_inter L ▸ Finset.disjoint_iff_inter_eq_empty.mp h)
      (part_nonempty hL).ne_empty

/-- **In an agreement forest with at least two parts, some part other than the root's is a
cluster**, so one edge prunes it from `T`. -/
private theorem exists_prunable_part {ρ : Y} {T T' : UnrootedBinaryTree Y}
    {F : Finpartition (Finset.univ : Finset Y)} (hF : IsRootedAgreementForest ρ T T' F)
    {Pρ : Finset Y} (hPρ : Pρ ∈ F.parts) (hρ : ρ ∈ Pρ) {L₁ : Finset Y} (hL₁ : L₁ ∈ F.parts)
    (hL₁Pρ : L₁ ≠ Pρ) :
    ∃ L ∈ F.parts, L ≠ Pρ ∧ L ∈ clusterSet T ρ := by
  classical
  have hρnot : ∀ L ∈ F.parts, L ≠ Pρ → ρ ∉ L := by
    intro L hL hLne hc
    exact hLne (F.eq_of_mem_parts hL hPρ hc hρ)
  set 𝒮 : Finset (Finset Y) := (clusterSet T ρ).filter
    (fun B => ∃ L ∈ F.parts, L ≠ Pρ ∧ L ⊆ B ∧ Disjoint Pρ B) with h𝒮
  have hmem : ∀ L ∈ F.parts, L ≠ Pρ → mrca ρ T L ∈ 𝒮 := by
    intro L hL hLne
    exact Finset.mem_filter.mpr ⟨(mrca_spec (part_nonempty hL) (hρnot L hL hLne)).1,
      L, hL, hLne, subset_mrca, (disjoint_mrca_root hF hL hPρ hρ hLne).symm⟩
  obtain ⟨B₀, hB₀, hmin⟩ := Finset.exists_min_image 𝒮 Finset.card ⟨_, hmem L₁ hL₁ hL₁Pρ⟩
  obtain ⟨hB₀cl, L₀, hL₀, hL₀ne, hL₀B₀, hdisjρ⟩ := Finset.mem_filter.mp hB₀
  refine ⟨L₀, hL₀, hL₀ne, ?_⟩
  have hρL₀ : ρ ∉ L₀ := hρnot L₀ hL₀ hL₀ne
  have hsub : B₀ ⊆ L₀ := by
    intro x hx
    by_contra hxL₀
    obtain ⟨L', hL', hxL'⟩ := F.exists_mem (Finset.mem_univ x)
    have hL'ne : L' ≠ L₀ := fun h => hxL₀ (h ▸ hxL')
    have hL'Pρ : L' ≠ Pρ := fun h => Finset.disjoint_left.mp hdisjρ (h ▸ hxL') hx
    have hmrL₀ : mrca ρ T L₀ ⊆ B₀ :=
      (mrca_spec (part_nonempty hL₀) hρL₀).2.2 B₀ hB₀cl hL₀B₀
    rcases disjoint_mrca_of_parts hF hL₀ hL' hL'ne.symm with h | h
    · have hcard := hmin _ (hmem L₀ hL₀ hL₀ne)
      have : mrca ρ T L₀ = B₀ :=
        (Finset.eq_of_subset_of_card_le hmrL₀ hcard)
      exact Finset.disjoint_left.mp h (this ▸ hx) hxL'
    · have hcard := hmin _ (hmem L' hL' hL'Pρ)
      have hmeet : x ∈ mrca ρ T L' := subset_mrca hxL'
      rcases (isBinaryHierarchy_clusterSet T ρ).2.2.2.1 _
        (mrca_spec (part_nonempty hL') (hρnot L' hL' hL'Pρ)).1 B₀ hB₀cl with hc | hc | hc
      · have : mrca ρ T L' = B₀ := Finset.eq_of_subset_of_card_le hc hcard
        obtain ⟨z, hz⟩ := part_nonempty hL₀
        exact Finset.disjoint_left.mp h (this ▸ hL₀B₀ hz) hz
      · obtain ⟨z, hz⟩ := part_nonempty hL₀
        exact Finset.disjoint_left.mp h (hc (hL₀B₀ hz)) hz
      · exact Finset.disjoint_left.mp hc hmeet hx
  rw [Finset.Subset.antisymm hL₀B₀ hsub]
  exact hB₀cl

end Prunable

/-! ### Regrafting a pruned subtree -/

section Graft

variable {α : Type} [DecidableEq α]

/-- Binary hierarchies on the same set are equal as soon as one contains the other. -/
private theorem eq_of_subset_hierarchy {S : Finset α} {H H' : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hH' : IsBinaryHierarchy S H') (h : H ⊆ H') : H = H' := by
  refine Finset.eq_of_subset_of_card_le h ?_
  have h1 := IsBinaryHierarchy.card_add_one hH
  have h2 := IsBinaryHierarchy.card_add_one hH'
  omega

/-- Restricting twice restricts once. -/
private theorem restr_restr {H : Finset (Finset α)} {U V : Finset α} (hVU : V ⊆ U) :
    restr (restr H U) V = restr H V := by
  ext C
  rw [mem_restr, mem_restr]
  constructor
  · rintro ⟨hne, D', hD', rfl⟩
    obtain ⟨-, D, hD, rfl⟩ := mem_restr.mp hD'
    exact ⟨hne, D, hD, by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hVU]⟩
  · rintro ⟨hne, D, hD, rfl⟩
    have hnesub : (D ∩ U) ≠ ∅ := by
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.nonempty_iff_ne_empty.mp ⟨z, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hz).1, hVU (Finset.mem_inter.mp hz).2⟩⟩
    exact ⟨hne, D ∩ U, mem_restr.mpr ⟨hnesub, D, hD, rfl⟩, by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hVU]⟩

/-- The restriction to a member of a hierarchy is the family of members inside it. -/
private theorem restr_eq_filter {S A : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hA : A ∈ H) : restr H A = H.filter (· ⊆ A) := by
  ext C
  rw [mem_restr, Finset.mem_filter]
  constructor
  · rintro ⟨hne, E, hE, rfl⟩
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rcases hH.2.2.2.1 E hE A hA with h | h | h
    · rw [Finset.inter_eq_left.mpr h]; exact ⟨hE, h⟩
    · rw [Finset.inter_eq_right.mpr h]; exact ⟨hA, le_rfl⟩
    · exact absurd (Finset.mem_inter.mp hz).2
        (Finset.disjoint_left.mp h (Finset.mem_inter.mp hz).1)
  · rintro ⟨hC, hCA⟩
    exact ⟨(hH.2.1 C hC).1.ne_empty, C, hC, Finset.inter_eq_left.mpr hCA⟩

end Graft

section GraftTree

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Pruning the subtree on `A` and regrafting it above `D`.** -/
private theorem exists_graft (ρ : Y) (T : UnrootedBinaryTree Y) {A D : Finset Y}
    (hA : A ∈ clusterSet T ρ) (hAS : A ≠ Finset.univ.erase ρ)
    (hD : D ∈ restr (clusterSet T ρ) (Finset.univ.erase ρ \ A)) :
    ∃ T₁ : UnrootedBinaryTree Y, A ∈ clusterSet T₁ ρ ∧ D ∈ clusterSet T₁ ρ ∧
      restr (clusterSet T₁ ρ) A = restr (clusterSet T ρ) A ∧
      restr (clusterSet T₁ ρ) (Finset.univ.erase ρ \ A) =
        restr (clusterSet T ρ) (Finset.univ.erase ρ \ A) ∧
      (∀ E ∈ restr (clusterSet T ρ) (Finset.univ.erase ρ \ A), D ⊆ E →
        A ∪ E ∈ clusterSet T₁ ρ) ∧
      (∀ E ∈ restr (clusterSet T ρ) (Finset.univ.erase ρ \ A), ¬ D ⊆ E →
        E ∈ clusterSet T₁ ρ) := by
  classical
  set S : Finset Y := Finset.univ.erase ρ with hSdef
  set H : Finset (Finset Y) := clusterSet T ρ with hHdef
  have hHb : IsBinaryHierarchy S H := isBinaryHierarchy_clusterSet T ρ
  set K : Finset (Finset Y) := restr H (S \ A) with hKdef
  have hAsub : A ⊆ S := (hHb.2.1 A hA).2
  have hAne : A.Nonempty := (hHb.2.1 A hA).1
  have hSAne : (S \ A).Nonempty := by
    rcases (S \ A).eq_empty_or_nonempty with he | h
    · exact absurd (Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.mp he)) hAS
    · exact h
  have hKb : IsBinaryHierarchy (S \ A) K := isBinaryHierarchy_restr hHb Finset.sdiff_subset hSAne
  have hJ : restr H A = H.filter (· ⊆ A) := restr_eq_filter hHb hA
  have hJb : IsBinaryHierarchy A (restr H A) := isBinaryHierarchy_restr hHb hAsub hAne
  have hKsub : ∀ E ∈ K, E ⊆ S \ A := fun E hE => (hKb.2.1 E hE).2
  have hdisjAK : ∀ E ∈ K, Disjoint A E := fun E hE =>
    Finset.disjoint_left.mpr fun z hz hzE => (Finset.mem_sdiff.mp (hKsub E hE hzE)).2 hz
  set G : Finset (Finset Y) := restr H A ∪ (K.filter (fun E => ¬ D ⊆ E ∨ E = D)) ∪
    ((K.filter (fun E => D ⊆ E)).image (fun E => A ∪ E)) with hGdef
  have hmemG : ∀ C ∈ G, (C ∈ restr H A) ∨ (C ∈ K ∧ (¬ D ⊆ C ∨ C = D)) ∨
      ∃ E ∈ K, D ⊆ E ∧ C = A ∪ E := by
    intro C hC
    simp only [hGdef, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hC
    rcases hC with (h | ⟨h1, h2⟩) | ⟨E, ⟨hE, hDE⟩, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨E, hE, hDE, rfl⟩)
  have hGne : ∀ C ∈ G, C.Nonempty ∧ C ⊆ S := by
    intro C hC
    rcases hmemG C hC with h | ⟨h, -⟩ | ⟨E, hE, -, rfl⟩
    · exact ⟨(hJb.2.1 C h).1, (hJb.2.1 C h).2.trans hAsub⟩
    · exact ⟨(hKb.2.1 C h).1, (hKb.2.1 C h).2.trans Finset.sdiff_subset⟩
    · exact ⟨hAne.inl, Finset.union_subset hAsub ((hKb.2.1 E hE).2.trans Finset.sdiff_subset)⟩
  have hDne : D.Nonempty := (hKb.2.1 D hD).1
  have key : ∀ {E₁ E₂ : Finset Y}, E₁ ∈ K → (¬ D ⊆ E₁ ∨ E₁ = D) → E₂ ∈ K → D ⊆ E₂ →
      E₁ ⊆ A ∪ E₂ ∨ A ∪ E₂ ⊆ E₁ ∨ Disjoint E₁ (A ∪ E₂) := by
    intro E₁ E₂ hE₁ hD₁ hE₂ hDE₂
    rcases hKb.2.2.2.1 E₁ hE₁ E₂ hE₂ with h | h | h
    · exact Or.inl (h.trans Finset.subset_union_right)
    · rcases hD₁ with hD₁ | rfl
      · exact absurd (hDE₂.trans h) hD₁
      · exact Or.inl (hDE₂.trans Finset.subset_union_right)
    · exact Or.inr (Or.inr (Finset.disjoint_union_right.mpr ⟨(hdisjAK E₁ hE₁).symm, h⟩))
  have hlam : ∀ C ∈ G, ∀ C' ∈ G, C ⊆ C' ∨ C' ⊆ C ∨ Disjoint C C' := by
    intro C hC C' hC'
    rcases hmemG C hC with hc | ⟨hc, hc2⟩ | ⟨E, hE, hDE, rfl⟩ <;>
      rcases hmemG C' hC' with hc' | ⟨hc', hc2'⟩ | ⟨E', hE', hDE', rfl⟩
    · exact hJb.2.2.2.1 C hc C' hc'
    · exact Or.inr (Or.inr ((hdisjAK C' hc').mono_left (hJb.2.1 C hc).2))
    · exact Or.inl ((hJb.2.1 C hc).2.trans Finset.subset_union_left)
    · exact Or.inr (Or.inr ((hdisjAK C hc).symm.mono_right (hJb.2.1 C' hc').2))
    · exact hKb.2.2.2.1 C hc C' hc'
    · exact key hc hc2 hE' hDE'
    · exact Or.inr (Or.inl ((hJb.2.1 C' hc').2.trans Finset.subset_union_left))
    · rcases key hc' hc2' hE hDE with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · rcases hKb.2.2.2.1 E hE E' hE' with h | h | h
      · exact Or.inl (Finset.union_subset_union_right h)
      · exact Or.inr (Or.inl (Finset.union_subset_union_right h))
      · obtain ⟨z, hz⟩ := hDne
        exact absurd (hDE' hz) (Finset.disjoint_left.mp h (hDE hz))
  obtain ⟨H₁, hH₁b, hGH₁⟩ :=
    exists_isBinaryHierarchy_superset (hAne.mono hAsub) hGne hlam
  obtain ⟨T₁, hT₁⟩ := exists_clusterSet_eq ρ H₁ hH₁b
  have hsubG : ∀ C ∈ G, C ∈ clusterSet T₁ ρ := fun C hC => hT₁ ▸ hGH₁ hC
  have hinJ : ∀ C ∈ restr H A, C ∈ G := fun C hC =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hC)
  have hprod₁ : ∀ E ∈ K, D ⊆ E → A ∪ E ∈ clusterSet T₁ ρ := fun E hE hDE =>
    hsubG _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨hE, hDE⟩, rfl⟩))
  have hprod₂ : ∀ E ∈ K, ¬ D ⊆ E → E ∈ clusterSet T₁ ρ := fun E hE hDE =>
    hsubG _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE, Or.inl hDE⟩)))
  have hDcl : D ∈ clusterSet T₁ ρ :=
    hsubG _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, Or.inr rfl⟩)))
  have hAcl : A ∈ clusterSet T₁ ρ :=
    hsubG _ (hinJ A (by rw [hJ]; exact Finset.mem_filter.mpr ⟨hA, le_rfl⟩))
  refine ⟨T₁, hAcl, hDcl, ?_, ?_, hprod₁, hprod₂⟩
  · refine (eq_of_subset_hierarchy hJb
      (isBinaryHierarchy_restr (hT₁ ▸ hH₁b) hAsub hAne) fun C hC => ?_).symm
    have hCA : C ⊆ A := (hJb.2.1 C hC).2
    exact mem_restr.mpr ⟨(hJb.2.1 C hC).1.ne_empty, C, hsubG C (hinJ C hC),
      Finset.inter_eq_left.mpr hCA⟩
  · refine (eq_of_subset_hierarchy hKb
      (isBinaryHierarchy_restr (hT₁ ▸ hH₁b) Finset.sdiff_subset hSAne) fun E hE => ?_).symm
    by_cases hDE : D ⊆ E
    · refine mem_restr.mpr ⟨(hKb.2.1 E hE).1.ne_empty, A ∪ E, hprod₁ E hE hDE, ?_⟩
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hKsub E hE)]
      have : A ∩ (S \ A) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_left.mpr fun z hz hz' => (Finset.mem_sdiff.mp hz').2 hz)
      rw [this, Finset.empty_union]
    · exact mem_restr.mpr ⟨(hKb.2.1 E hE).1.ne_empty, E, hprod₂ E hE hDE,
        Finset.inter_eq_left.mpr (hKsub E hE)⟩

end GraftTree

/-! ### Merging two parts -/

section Merge

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Merging two parts of a partition. -/
private def mergeAt (F : Finpartition (Finset.univ : Finset Y)) (A Lj : Finset Y) :
    Finset (Finset Y) :=
  insert (A ∪ Lj) ((F.parts.erase A).erase Lj)

private theorem mem_mergeAt {F : Finpartition (Finset.univ : Finset Y)} {A Lj M : Finset Y} :
    M ∈ mergeAt F A Lj ↔ M = A ∪ Lj ∨ (M ∈ F.parts ∧ M ≠ A ∧ M ≠ Lj) := by
  simp only [mergeAt, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h3, h2, h1⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h3, h2, h1⟩

/-- Merging two parts gives a partition. The hypothesis that the two parts differ is not
needed to build it; it is what makes the result have one part fewer (`card_mergeAt`). -/
private def mergedPartition (F : Finpartition (Finset.univ : Finset Y)) {A Lj : Finset Y}
    (hA : A ∈ F.parts) (hLj : Lj ∈ F.parts) (_hne : A ≠ Lj) :
    Finpartition (Finset.univ : Finset Y) where
  parts := mergeAt F A Lj
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro M hM N hN hMN
    simp only [Finset.mem_coe, mem_mergeAt] at hM hN
    have key : ∀ {P : Finset Y}, P ∈ F.parts → P ≠ A → P ≠ Lj →
        Disjoint (id P) (id (A ∪ Lj)) := by
      intro P hP hPA hPLj
      exact Finset.disjoint_union_right.mpr ⟨F.disjoint hP hA hPA, F.disjoint hP hLj hPLj⟩
    rcases hM with rfl | ⟨hMp, hMA, hMLj⟩ <;> rcases hN with rfl | ⟨hNp, hNA, hNLj⟩
    · exact absurd rfl hMN
    · exact (key hNp hNA hNLj).symm
    · exact key hMp hMA hMLj
    · exact F.disjoint hMp hNp hMN
  sup_parts := by
    have hle : ∀ M ∈ mergeAt F A Lj, M ⊆ (mergeAt F A Lj).sup id := fun M hM =>
      Finset.le_sup (f := id) hM
    refine Finset.Subset.antisymm (Finset.subset_univ _) fun z _ => ?_
    obtain ⟨P, hP, hzP⟩ := F.exists_mem (Finset.mem_univ z)
    by_cases hPA : P = A
    · exact hle _ (mem_mergeAt.mpr (Or.inl rfl)) (Finset.mem_union_left Lj (hPA ▸ hzP))
    by_cases hPLj : P = Lj
    · exact hle _ (mem_mergeAt.mpr (Or.inl rfl)) (Finset.mem_union_right A (hPLj ▸ hzP))
    · exact hle _ (mem_mergeAt.mpr (Or.inr ⟨hP, hPA, hPLj⟩)) hzP
  bot_notMem := by
    simp only [mergeAt, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨-, -, h⟩)
    · obtain ⟨z, hz⟩ := part_nonempty hA
      exact absurd (h ▸ Finset.mem_union_left Lj hz) (by simp)
    · exact F.bot_notMem h

/-- Merging two distinct parts reduces the number of parts by one. -/
private theorem card_mergeAt {F : Finpartition (Finset.univ : Finset Y)} {A Lj : Finset Y}
    (hA : A ∈ F.parts) (hLj : Lj ∈ F.parts) (hne : A ≠ Lj) :
    (mergeAt F A Lj).card + 1 = F.parts.card := by
  have hnotmem : A ∪ Lj ∉ (F.parts.erase A).erase Lj := by
    intro h
    have h1 := Finset.mem_erase.mp h
    have h2 := Finset.mem_erase.mp h1.2
    obtain ⟨z, hz⟩ := part_nonempty hA
    exact Finset.disjoint_left.mp (F.disjoint h2.2 hA h2.1) (Finset.mem_union_left Lj hz) hz
  have hLjmem : Lj ∈ F.parts.erase A := Finset.mem_erase.mpr ⟨hne.symm, hLj⟩
  rw [mergeAt, Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hLjmem,
    Finset.card_erase_of_mem hA]
  have h1 : 1 ≤ F.parts.card := Finset.card_pos.mpr ⟨A, hA⟩
  have h2 : 2 ≤ F.parts.card := Finset.one_lt_card.mpr ⟨A, hA, Lj, hLj, hne⟩
  omega

end Merge

/-! ### Choosing where to regraft -/

section Attach

variable {α : Type} [DecidableEq α]

/-- A smallest member of `K` meeting `Lj'` in a prescribed member of the restriction. -/
private theorem exists_attach {K : Finset (Finset α)} {U Lj' G : Finset α}
    (hKb : IsBinaryHierarchy U K) (hG : G ∈ restr K Lj') :
    ∃ D ∈ K, D ∩ Lj' = G ∧ ∀ E ∈ K, G ⊆ E ∩ Lj' → D ⊆ E := by
  classical
  obtain ⟨hGne, D₀, hD₀, hD₀G⟩ := mem_restr.mp hG
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image (K.filter (fun E => E ∩ Lj' = G))
    Finset.card ⟨D₀, Finset.mem_filter.mpr ⟨hD₀, hD₀G⟩⟩
  obtain ⟨hDK, hDG⟩ := Finset.mem_filter.mp hD
  refine ⟨D, hDK, hDG, fun E hE hGE => ?_⟩
  obtain ⟨z, hzG⟩ := Finset.nonempty_iff_ne_empty.mpr hGne
  rcases hKb.2.2.2.1 D hDK E hE with h | h | h
  · exact h
  · have hEG : E ∩ Lj' = G :=
      Finset.Subset.antisymm (by rw [← hDG]; exact Finset.inter_subset_inter_right h) hGE
    exact le_of_eq (Finset.eq_of_subset_of_card_le h
      (hmin E (Finset.mem_filter.mpr ⟨hE, hEG⟩))).symm
  · have hzD : z ∈ D := by
      have hzDL : z ∈ D ∩ Lj' := by rw [hDG]; exact hzG
      exact (Finset.mem_inter.mp hzDL).1
    exact absurd (Finset.mem_inter.mp (hGE hzG)).1 (Finset.disjoint_left.mp h hzD)

/-- A smallest member of a hierarchy that contains `A` and meets `Lj'`, for nonempty subsets `A` and
`Lj'` of the ground set. -/
private theorem exists_attach_target {S A Lj' : Finset α} {H' : Finset (Finset α)}
    (hH'b : IsBinaryHierarchy S H') (hAsub : A ⊆ S) (hAne : A.Nonempty) (hLj'ne : Lj'.Nonempty)
    (hLj'sub : Lj' ⊆ S) :
    ∃ M ∈ H', A ⊆ M ∧ (M ∩ Lj').Nonempty ∧
      ∀ C ∈ H', A ⊆ C → (C ∩ Lj').Nonempty → M ⊆ C := by
  classical
  obtain ⟨z, hzLj⟩ := hLj'ne
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image
    (H'.filter (fun C => A ⊆ C ∧ (C ∩ Lj').Nonempty)) Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨hH'b.1, hAsub, ⟨z, Finset.mem_inter.mpr ⟨hLj'sub hzLj, hzLj⟩⟩⟩⟩
  obtain ⟨hMH, hAM, hMLj⟩ := Finset.mem_filter.mp hM
  refine ⟨M, hMH, hAM, hMLj, fun C hC hAC hCLj => ?_⟩
  have hcard := hmin C (Finset.mem_filter.mpr ⟨hC, hAC, hCLj⟩)
  rcases hH'b.2.2.2.1 M hMH C hC with h | h | h
  · exact h
  · exact le_of_eq (Finset.eq_of_subset_of_card_le h hcard).symm
  · obtain ⟨a, ha⟩ := hAne
    exact absurd (hAC ha) (Finset.disjoint_left.mp h (hAM ha))

end Attach

/-! ### One prune-and-regraft that merges two parts -/

section StepMerge

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The complement of a set away from the root. -/
private theorem compl_erase (ρ : Y) {A : Finset Y} :
    (Aᶜ : Finset Y).erase ρ = Finset.univ.erase ρ \ A := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ]
  tauto

omit [Fintype Y] in
/-- The taxa of the merged part. -/
private theorem merge_erase {ρ : Y} {A Lj : Finset Y} (hρA : ρ ∉ A) :
    (A ∪ Lj).erase ρ = A ∪ Lj.erase ρ := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_union]
  constructor
  · rintro ⟨hzρ, hz | hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hzρ, hz⟩
  · rintro (hz | ⟨hzρ, hz⟩)
    · exact ⟨fun h => hρA (h ▸ hz), Or.inl hz⟩
    · exact ⟨hzρ, Or.inr hz⟩

private theorem inter_sdiff_erase {ρ : Y} {B A : Finset Y} (hρ : ρ ∉ B) :
    B ∩ (Finset.univ.erase ρ \ A) = B \ A := by
  ext z
  constructor
  · intro hz
    rw [Finset.mem_inter] at hz
    exact Finset.mem_sdiff.mpr ⟨hz.1, (Finset.mem_sdiff.mp hz.2).2⟩
  · intro hz
    rw [Finset.mem_sdiff] at hz
    refine Finset.mem_inter.mpr ⟨hz.1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩, hz.2⟩⟩
    intro h
    exact hρ (h ▸ hz.1)

omit [Fintype Y] in
private theorem union_inter_union (A E V : Finset Y) :
    (A ∪ E) ∩ (A ∪ V) = A ∪ (E ∩ V) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

omit [Fintype Y] in
private theorem inter_union_of_subset {C A V : Finset Y} (h : A ⊆ C) :
    C ∩ (A ∪ V) = A ∪ (C ∩ V) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hz, hz'⟩ => hz'.imp id (fun hzV => ⟨hz, hzV⟩),
    fun hz => hz.elim (fun hzA => ⟨h hzA, Or.inl hzA⟩)
      (fun ⟨hzC, hzV⟩ => ⟨hzC, Or.inr hzV⟩)⟩

omit [Fintype Y] in
private theorem inter_union_of_disjoint {C A V : Finset Y} (h : Disjoint C A) :
    C ∩ (A ∪ V) = C ∩ V := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hz, hz'⟩ => ⟨hz, hz'.resolve_left (Finset.disjoint_left.mp h hz)⟩,
    fun ⟨hz, hz'⟩ => ⟨hz, Or.inr hz'⟩⟩

omit [Fintype Y] in
private theorem inter_union_of_empty {C A V : Finset Y} (h : C ∩ V = ∅) :
    C ∩ (A ∪ V) = C ∩ A := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hz, hzA | hzV⟩
    · exact ⟨hz, hzA⟩
    · exact absurd (Finset.mem_inter.mpr ⟨hz, hzV⟩) (by simp [h])
  · exact fun ⟨hz, hzA⟩ => ⟨hz, Or.inl hzA⟩

/-- A smallest member of a hierarchy containing a nonempty subset. -/
private theorem exists_min_cluster_of_hierarchy {α : Type} [DecidableEq α] {U : Finset α}
    {K : Finset (Finset α)} (hKb : IsBinaryHierarchy U K) {N : Finset α} (hNne : N.Nonempty)
    (hNU : N ⊆ U) : ∃ E ∈ K, N ⊆ E ∧ ∀ C ∈ K, N ⊆ C → E ⊆ C := by
  classical
  obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image (K.filter (N ⊆ ·)) Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨hKb.1, hNU⟩⟩
  obtain ⟨hEK, hNE⟩ := Finset.mem_filter.mp hE
  refine ⟨E, hEK, hNE, fun C hC hNC => ?_⟩
  have hcard := hmin C (Finset.mem_filter.mpr ⟨hC, hNC⟩)
  rcases hKb.2.2.2.1 E hEK C hC with h | h | h
  · exact h
  · exact le_of_eq (Finset.eq_of_subset_of_card_le h hcard).symm
  · obtain ⟨z, hz⟩ := hNne
    exact absurd (hNC hz) (Finset.disjoint_left.mp h (hNE hz))

/-- **The prune-and-regraft that moves `A` beside `Lj`**, when `Lj` has taxa besides the root. -/
private theorem exists_step_merge {ρ : Y} {T T' : UnrootedBinaryTree Y} {A Lj : Finset Y}
    (hρA : ρ ∉ A) (hAne : A.Nonempty) (hAcl : A ∈ clusterSet T ρ)
    (hAS : A ≠ Finset.univ.erase ρ)
    (hAagree : restr (clusterSet T ρ) A = restr (clusterSet T' ρ) A)
    (hLjagree : restr (clusterSet T ρ) (Lj.erase ρ) = restr (clusterSet T' ρ) (Lj.erase ρ))
    (hLj'ne : (Lj.erase ρ).Nonempty) (hdisjALj : Disjoint A Lj)
    (hM' : Disjoint (mrca ρ T' A) Lj) :
    ∃ T₁ : UnrootedBinaryTree Y, IsRSPRStep ρ T T₁ ∧ A ∈ clusterSet T₁ ρ ∧
      restr (clusterSet T₁ ρ) A = restr (clusterSet T ρ) A ∧
      restr (clusterSet T₁ ρ) (Finset.univ.erase ρ \ A) =
        restr (clusterSet T ρ) (Finset.univ.erase ρ \ A) ∧
      restr (clusterSet T₁ ρ) ((A ∪ Lj).erase ρ) =
        restr (clusterSet T' ρ) ((A ∪ Lj).erase ρ) ∧
      ∀ N : Finset Y, N.Nonempty → Disjoint N A →
        Disjoint (spanVerts T N) (spanVerts T Lj) →
        Disjoint (spanVerts T₁ N) (spanVerts T₁ (A ∪ Lj)) := by
  classical
  set S : Finset Y := Finset.univ.erase ρ with hSdef
  set H : Finset (Finset Y) := clusterSet T ρ with hHdef
  set H' : Finset (Finset Y) := clusterSet T' ρ with hH'def
  set Lj' : Finset Y := Lj.erase ρ with hLj'def
  have hHb : IsBinaryHierarchy S H := isBinaryHierarchy_clusterSet T ρ
  have hH'b : IsBinaryHierarchy S H' := isBinaryHierarchy_clusterSet T' ρ
  have hAsub : A ⊆ S := (hHb.2.1 A hAcl).2
  have hSAne : (S \ A).Nonempty := by
    rcases (S \ A).eq_empty_or_nonempty with he | h
    · exact absurd (Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.mp he)) hAS
    · exact h
  set K : Finset (Finset Y) := restr H (S \ A) with hKdef
  have hKb : IsBinaryHierarchy (S \ A) K := isBinaryHierarchy_restr hHb Finset.sdiff_subset hSAne
  have hdisjALj' : Disjoint A Lj' :=
    Finset.disjoint_left.mpr fun z hz hz' =>
      Finset.disjoint_left.mp hdisjALj hz (Finset.mem_erase.mp hz').2
  have hLj'sub : Lj' ⊆ S \ A := by
    intro z hz
    obtain ⟨hzρ, hzLj⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzρ, Finset.mem_univ z⟩,
      fun hzA => Finset.disjoint_left.mp hdisjALj hzA hzLj⟩
  have hrestrLj : restr K Lj' = restr H' Lj' := by rw [hKdef, restr_restr hLj'sub, hLjagree]
  set W : Finset Y := A ∪ Lj' with hWdef
  have hWsub : W ⊆ S := Finset.union_subset hAsub (hLj'sub.trans Finset.sdiff_subset)
  have hWne : W.Nonempty := hAne.inl
  obtain ⟨M, hMH', hAM, hMLj, hMmin⟩ :=
    exists_attach_target hH'b hAsub hAne hLj'ne (hLj'sub.trans Finset.sdiff_subset)
  have hGmemK : M ∩ Lj' ∈ restr K Lj' := by
    rw [hrestrLj]; exact mem_restr.mpr ⟨hMLj.ne_empty, M, hMH', rfl⟩
  obtain ⟨D, hDK, hDG, hDabove⟩ := exists_attach hKb hGmemK
  obtain ⟨T₁, hAcl₁, hDcl₁, hrA, hrSA, hprod₁, hprod₂⟩ := exists_graft ρ T hAcl hAS hDK
  set H₁ : Finset (Finset Y) := clusterSet T₁ ρ with hH₁def
  have hH₁b : IsBinaryHierarchy S H₁ := isBinaryHierarchy_clusterSet T₁ ρ
  have hKdisjA : ∀ E ∈ K, Disjoint E A := fun E hE =>
    Finset.disjoint_left.mpr fun z hz hzA => (Finset.mem_sdiff.mp ((hKb.2.1 E hE).2 hz)).2 hzA
  have hmemE : ∀ G₀ ∈ restr H' Lj', ∃ E ∈ K, E ∩ Lj' = G₀ := by
    intro G₀ hG₀
    rw [← hrestrLj] at hG₀
    obtain ⟨-, E, hE, hEG⟩ := mem_restr.mp hG₀
    exact ⟨E, hE, hEG⟩
  refine ⟨T₁, ⟨A, hρA, mem_edgeSplits_of_mem_clusterSet hAcl,
    mem_edgeSplits_of_mem_clusterSet hAcl₁, ?_, ?_⟩, hAcl₁, hrA, hrSA, ?_, ?_⟩
  · rw [rootedRestrictionsAgree_iff, compl_erase ρ, ← hSdef, ← hHdef, ← hH₁def, hrSA]
  · rw [rootedRestrictionsAgree_iff, Finset.erase_insert hρA, ← hHdef, ← hH₁def, hrA]
  · rw [merge_erase hρA, ← hLj'def, ← hWdef]
    refine (eq_of_subset_hierarchy (isBinaryHierarchy_restr hH'b hWsub hWne)
      (isBinaryHierarchy_restr hH₁b hWsub hWne) fun C hC => ?_).symm
    obtain ⟨hCne, C', hC'H, hC'W⟩ := mem_restr.mp hC
    by_cases hCLj : (C' ∩ Lj').Nonempty
    · by_cases hCA : Disjoint C' A
      · -- the cluster misses the pruned set
        have hCLj' : C' ∩ Lj' = C := by rw [← hC'W, hWdef, inter_union_of_disjoint hCA]
        obtain ⟨E, hEK, hELj⟩ := hmemE C (mem_restr.mpr ⟨hCne, C', hC'H, hCLj'⟩)
        by_cases hDE : D ⊆ E
        · have hGC : M ∩ Lj' ⊆ C := by
            rw [← hELj, ← hDG]; exact Finset.inter_subset_inter_right hDE
          have hCG : C ⊆ M ∩ Lj' := by
            rcases hH'b.2.2.2.1 C' hC'H M hMH' with h | h | h
            · rw [← hCLj']; exact Finset.inter_subset_inter_right h
            · obtain ⟨a, ha⟩ := hAne
              exact absurd (h (hAM ha)) (fun hc => Finset.disjoint_left.mp hCA hc ha)
            · obtain ⟨w, hw⟩ := hMLj
              have hwC' : w ∈ C' := by
                have h2 : w ∈ C' ∩ Lj' := by rw [hCLj']; exact hGC hw
                exact (Finset.mem_inter.mp h2).1
              exact absurd (Finset.mem_inter.mp hw).1 (Finset.disjoint_left.mp h hwC')
          refine mem_restr.mpr ⟨hCne, D, hDcl₁, ?_⟩
          rw [hWdef, inter_union_of_disjoint (hKdisjA D hDK), hDG]
          exact Finset.Subset.antisymm hGC hCG
        · refine mem_restr.mpr ⟨hCne, E, hprod₂ E hEK hDE, ?_⟩
          rw [hWdef, inter_union_of_disjoint (hKdisjA E hEK), hELj]
      · -- the cluster meets the pruned set, hence contains it
        rw [Finset.not_disjoint_iff] at hCA
        obtain ⟨a, haC, haA⟩ := hCA
        have hAC' : A ⊆ C' := by
          rcases hH'b.2.2.2.1 C' hC'H (mrca ρ T' A) (mrca_spec hAne hρA).1 with h | h | h
          · obtain ⟨z, hz⟩ := hCLj
            exact absurd (h (Finset.mem_inter.mp hz).1) (fun hzM =>
              Finset.disjoint_left.mp hM' hzM
                (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).2)
          · exact (mrca_spec hAne hρA).2.1.trans h
          · exact absurd (subset_mrca haA) (Finset.disjoint_left.mp h haC)
        have hMC' : M ⊆ C' := hMmin C' hC'H hAC' hCLj
        obtain ⟨E, hEK, hELj⟩ := hmemE (C' ∩ Lj')
          (mem_restr.mpr ⟨hCLj.ne_empty, C', hC'H, rfl⟩)
        have hDE : D ⊆ E := hDabove E hEK (by
          rw [hELj]; exact Finset.inter_subset_inter_right hMC')
        refine mem_restr.mpr ⟨hCne, A ∪ E, hprod₁ E hEK hDE, ?_⟩
        rw [hWdef, union_inter_union, hELj, ← inter_union_of_subset hAC', ← hWdef, hC'W]
    · -- the cluster misses the other part, so it lies inside the pruned set
      have hCA' : C = C' ∩ A := by
        rw [← hC'W, hWdef, inter_union_of_empty (Finset.not_nonempty_iff_eq_empty.mp hCLj)]
      have hmemA : C ∈ restr H₁ A := by
        rw [hrA, hAagree, hCA']
        exact mem_restr.mpr ⟨by rw [← hCA']; exact hCne, C', hC'H, rfl⟩
      rw [restr_eq_filter hH₁b hAcl₁, Finset.mem_filter] at hmemA
      refine mem_restr.mpr ⟨hCne, C, hmemA.1, ?_⟩
      rw [hWdef]
      exact Finset.inter_eq_left.mpr (hmemA.2.trans Finset.subset_union_left)
  · -- separation of the merged part from any other part
    intro N hNne hNA hsep
    have hLjne : Lj.Nonempty := hLj'ne.mono (Finset.erase_subset ρ Lj)
    obtain ⟨B, hB, hLjB, hNB⟩ := exists_split_of_disjoint_spanVerts T hLjne hNne hsep.symm
    by_cases hρB : ρ ∈ B
    · have hBc : Bᶜ ∈ H := mem_clusterSet_of_mem_edgeSplits
        (compl_mem_edgeSplits (ρ := ρ) hB) (by simpa using hρB)
      have hNBc : N ⊆ Bᶜ := fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hNB hz)
      have hEne : (Bᶜ \ A) ≠ ∅ := by
        obtain ⟨z, hz⟩ := hNne
        exact Finset.nonempty_iff_ne_empty.mp
          ⟨z, Finset.mem_sdiff.mpr ⟨hNBc hz, Finset.disjoint_left.mp hNA hz⟩⟩
      have hEK : Bᶜ \ A ∈ K := mem_restr.mpr ⟨hEne, Bᶜ, hBc, by
        rw [hSdef, inter_sdiff_erase (by simpa using hρB)]⟩
      have hDE : ¬ D ⊆ Bᶜ \ A := by
        intro hc
        obtain ⟨z, hz⟩ := hMLj
        have hzD : z ∈ D := by
          have : z ∈ D ∩ Lj' := by rw [hDG]; exact hz
          exact (Finset.mem_inter.mp this).1
        have hzLj : z ∈ Lj := (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).2
        exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hc hzD)).1) (hLjB hzLj)
      refine disjoint_spanVerts_of_split T₁ (mem_edgeSplits_of_mem_clusterSet
        (hprod₂ _ hEK hDE)) (fun z hz => Finset.mem_sdiff.mpr
          ⟨hNBc hz, Finset.disjoint_left.mp hNA hz⟩) ?_
      refine Finset.disjoint_left.mpr fun z hz hz' => ?_
      rcases Finset.mem_union.mp hz with hz | hz
      · exact (Finset.mem_sdiff.mp hz').2 hz
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz').1) (hLjB hz)
    · have hBcl : B ∈ H := mem_clusterSet_of_mem_edgeSplits hB hρB
      have hLjsub : Lj' ⊆ B \ A := fun z hz => Finset.mem_sdiff.mpr
        ⟨hLjB (Finset.mem_erase.mp hz).2, fun hzA => Finset.disjoint_left.mp hdisjALj' hzA hz⟩
      have hEne : (B \ A) ≠ ∅ := (hLj'ne.mono hLjsub).ne_empty
      have hEK : B \ A ∈ K := mem_restr.mpr ⟨hEne, B, hBcl, by
        rw [hSdef, inter_sdiff_erase hρB]⟩
      have hDE : D ⊆ B \ A := hDabove _ hEK
        (Finset.subset_inter (fun z hz => hLjsub (Finset.mem_inter.mp hz).2)
          Finset.inter_subset_right)
      have hLjeq : Lj = Lj' := by
        rw [hLj'def]
        exact (Finset.erase_eq_of_notMem fun hc => hρB (hLjB hc)).symm
      refine (disjoint_spanVerts_of_split T₁ (mem_edgeSplits_of_mem_clusterSet
        (hprod₁ _ hEK hDE)) ?_ ?_).symm
      · rw [hLjeq]
        exact Finset.union_subset_union_right hLjsub
      · refine Finset.disjoint_left.mpr fun z hz hz' => ?_
        rcases Finset.mem_union.mp hz' with hz' | hz'
        · exact Finset.disjoint_left.mp hNA hz hz'
        · exact Finset.disjoint_left.mp hNB hz (Finset.mem_sdiff.mp hz').1

/-- **The prune-and-regraft that moves `A` to the root**, when the root's part is `{ρ}`. -/
private theorem exists_step_merge_root {ρ : Y} {T T' : UnrootedBinaryTree Y} {A : Finset Y}
    (hρA : ρ ∉ A) (hAcl : A ∈ clusterSet T ρ)
    (hAS : A ≠ Finset.univ.erase ρ)
    (hAagree : restr (clusterSet T ρ) A = restr (clusterSet T' ρ) A) :
    ∃ T₁ : UnrootedBinaryTree Y, IsRSPRStep ρ T T₁ ∧ A ∈ clusterSet T₁ ρ ∧
      restr (clusterSet T₁ ρ) A = restr (clusterSet T ρ) A ∧
      restr (clusterSet T₁ ρ) (Finset.univ.erase ρ \ A) =
        restr (clusterSet T ρ) (Finset.univ.erase ρ \ A) ∧
      restr (clusterSet T₁ ρ) ((A ∪ {ρ}).erase ρ) =
        restr (clusterSet T' ρ) ((A ∪ {ρ}).erase ρ) ∧
      ∀ N : Finset Y, N.Nonempty → ρ ∉ N → Disjoint N A →
        Disjoint (spanVerts T₁ N) (spanVerts T₁ (A ∪ {ρ})) := by
  classical
  set S : Finset Y := Finset.univ.erase ρ with hSdef
  set H : Finset (Finset Y) := clusterSet T ρ with hHdef
  have hHb : IsBinaryHierarchy S H := isBinaryHierarchy_clusterSet T ρ
  have hAsub : A ⊆ S := (hHb.2.1 A hAcl).2
  have hSAne : (S \ A).Nonempty := by
    rcases (S \ A).eq_empty_or_nonempty with he | h
    · exact absurd (Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.mp he)) hAS
    · exact h
  set K : Finset (Finset Y) := restr H (S \ A) with hKdef
  have hKb : IsBinaryHierarchy (S \ A) K := isBinaryHierarchy_restr hHb Finset.sdiff_subset hSAne
  have hDK : S \ A ∈ K := mem_restr.mpr ⟨hSAne.ne_empty, S, hHb.1,
    Finset.inter_eq_right.mpr Finset.sdiff_subset⟩
  obtain ⟨T₁, hAcl₁, hDcl₁, hrA, hrSA, hprod₁, hprod₂⟩ := exists_graft ρ T hAcl hAS hDK
  set H₁ : Finset (Finset Y) := clusterSet T₁ ρ with hH₁def
  have hAW : (A ∪ ({ρ} : Finset Y)).erase ρ = A := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hz, h⟩ => h.resolve_right hz, fun hz => ⟨fun h => hρA (h ▸ hz), Or.inl hz⟩⟩
  have hKmem : ∀ E ∈ K, E ∈ H₁ := by
    intro E hE
    by_cases hDE : S \ A ⊆ E
    · have : E = S \ A := Finset.Subset.antisymm (hKb.2.1 E hE).2 hDE
      rw [this]; exact hDcl₁
    · exact hprod₂ E hE hDE
  refine ⟨T₁, ⟨A, hρA, mem_edgeSplits_of_mem_clusterSet hAcl,
    mem_edgeSplits_of_mem_clusterSet hAcl₁, ?_, ?_⟩, hAcl₁, hrA, hrSA, ?_, ?_⟩
  · rw [rootedRestrictionsAgree_iff, compl_erase ρ, ← hSdef, ← hHdef, ← hH₁def, hrSA]
  · rw [rootedRestrictionsAgree_iff, Finset.erase_insert hρA, ← hHdef, ← hH₁def, hrA]
  · rw [hAW, hrA, hAagree]
  · intro N hNne hρN hNA
    have hNsub : N ⊆ S \ A := fun z hz => Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h => hρN (h ▸ hz), Finset.mem_univ z⟩,
        Finset.disjoint_left.mp hNA hz⟩
    obtain ⟨E, hEK, hNE, hEmin⟩ := exists_min_cluster_of_hierarchy hKb hNne hNsub
    refine disjoint_spanVerts_of_split T₁ (mem_edgeSplits_of_mem_clusterSet (hKmem E hEK))
      hNE ?_
    refine Finset.disjoint_left.mpr fun z hz hzE => ?_
    have hzSA : z ∈ S \ A := (hKb.2.1 E hEK).2 hzE
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_sdiff.mp hzSA).2 hz
    · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzSA).1).1
        (Finset.mem_singleton.mp hz)

end StepMerge

/-! ### The rSPR distance is at most the maximum agreement forest number -/

section DirectionB

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- One rSPR operation in front of a sequence of them. -/
private theorem rsprReachIn_cons {ρ : Y} {T T₁ T' : UnrootedBinaryTree Y} {k : ℕ}
    (hstep : IsRSPRStep ρ T T₁) (h : RSPRReachIn ρ k T₁ T') : RSPRReachIn ρ (k + 1) T T' := by
  obtain ⟨f, hf0, hlast, hsteps⟩ := h
  refine ⟨Fin.cons T f, by simp, ?_, fun i => ?_⟩
  · rw [show Fin.last (k + 1) = (Fin.last k).succ from (Fin.succ_last k).symm, Fin.cons_succ]
    exact hlast
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hf0] using hstep
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hsteps j

/-- A tree with a taxon besides the root is reached from itself by one rSPR operation. -/
private theorem isRSPRStep_refl {ρ : Y} (T : UnrootedBinaryTree Y) {x : Y} (hx : x ≠ ρ) :
    IsRSPRStep ρ T T := by
  have hxmem : ({x} : Finset Y) ∈ clusterSet T ρ :=
    (isBinaryHierarchy_clusterSet T ρ).2.2.1 x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  exact ⟨{x}, by simpa using Ne.symm hx, mem_edgeSplits_of_mem_clusterSet hxmem,
    mem_edgeSplits_of_mem_clusterSet hxmem, fun _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- Ancestors that meet are nested. -/
private theorem mrca_nested {ρ : Y} {T' : UnrootedBinaryTree Y} {L L' : Finset Y}
    (hLne : L.Nonempty) (hL'ne : L'.Nonempty)
    (hmeet : ¬ Disjoint (mrca ρ T' L) (mrca ρ T' L')) :
    mrca ρ T' L ⊆ mrca ρ T' L' ∨ mrca ρ T' L' ⊆ mrca ρ T' L := by
  by_cases hρL : ρ ∈ L
  · rw [mrca_of_mem hρL]; exact Or.inr (Finset.subset_univ _)
  by_cases hρL' : ρ ∈ L'
  · rw [mrca_of_mem hρL']; exact Or.inl (Finset.subset_univ _)
  rcases (isBinaryHierarchy_clusterSet T' ρ).2.2.2.1 _ (mrca_spec hLne hρL).1 _
    (mrca_spec hL'ne hρL').1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hmeet

/-- The ancestor of a nonempty set away from the root is smaller than everything. -/
private theorem mrca_card_lt {ρ : Y} {T' : UnrootedBinaryTree Y} {L : Finset Y}
    (hne : L.Nonempty) (hρ : ρ ∉ L) :
    (mrca ρ T' L).card < (Finset.univ : Finset Y).card := by
  have hsub : mrca ρ T' L ⊆ Finset.univ.erase ρ :=
    ((isBinaryHierarchy_clusterSet T' ρ).2.1 _ (mrca_spec hne hρ).1).2
  have h1 : (mrca ρ T' L).card ≤ (Finset.univ.erase ρ).card := Finset.card_le_card hsub
  have h2 : (Finset.univ.erase ρ).card + 1 = (Finset.univ : Finset Y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ρ)]
    have : 0 < (Finset.univ : Finset Y).card := Finset.card_pos.mpr ⟨ρ, Finset.mem_univ ρ⟩
    omega
  omega

/-- The ancestor of a union with a part above it. -/
private theorem mrca_union {ρ : Y} {T' : UnrootedBinaryTree Y} {A Lj : Finset Y}
    (hρA : ρ ∉ A) (hAne : A.Nonempty) (hLjne : Lj.Nonempty)
    (hsub : mrca ρ T' A ⊆ mrca ρ T' Lj) : mrca ρ T' (A ∪ Lj) = mrca ρ T' Lj := by
  by_cases hρLj : ρ ∈ Lj
  · rw [mrca_of_mem hρLj, mrca_of_mem (Finset.mem_union_right A hρLj)]
  · have hρU : ρ ∉ A ∪ Lj := fun h => (Finset.mem_union.mp h).elim hρA hρLj
    have hUne : (A ∪ Lj).Nonempty := hAne.inl
    refine Finset.Subset.antisymm ?_ ?_
    · exact (mrca_spec hUne hρU).2.2 _ (mrca_spec hLjne hρLj).1
        (Finset.union_subset (subset_mrca.trans hsub) (mrca_spec hLjne hρLj).2.1)
    · exact (mrca_spec hLjne hρLj).2.2 _ (mrca_spec hUne hρU).1
        (Finset.Subset.trans Finset.subset_union_right subset_mrca)

/-- **The merged part is separated from every other part in the target tree**, when the ancestor of
`Lj` is a smallest one among the ancestors of parts strictly above that of `A`. -/
private theorem disjoint_spanVerts_merged {ρ : Y} {T' : UnrootedBinaryTree Y}
    {A Lj N : Finset Y} (hρA : ρ ∉ A) (hAne : A.Nonempty) (hLjne : Lj.Nonempty)
    (hNne : N.Nonempty) (hstrict : mrca ρ T' A ⊂ mrca ρ T' Lj)
    (hminN : mrca ρ T' A ⊂ mrca ρ T' N → (mrca ρ T' Lj).card ≤ (mrca ρ T' N).card)
    (hLjN : Disjoint (mrca ρ T' Lj) N ∨ Disjoint (mrca ρ T' N) Lj)
    (hAN : Disjoint (mrca ρ T' A) N ∨ Disjoint (mrca ρ T' N) A) :
    Disjoint (spanVerts T' (A ∪ Lj)) (spanVerts T' N) := by
  refine (disjoint_spanVerts_iff_mrca (ρ := ρ) hAne.inl hNne).mpr ?_
  rw [mrca_union hρA hAne hLjne hstrict.le]
  rcases hLjN with h | h
  · exact Or.inl h
  rcases hAN with h' | h'
  · -- the ancestor of `N` lies strictly above that of `A`, contradicting the choice of `Lj`
    by_cases hNA : Disjoint (mrca ρ T' N) A
    · exact Or.inr (Finset.disjoint_union_right.mpr ⟨hNA, h⟩)
    exfalso
    rw [Finset.not_disjoint_iff] at hNA
    obtain ⟨a, haN, haA⟩ := hNA
    have hsubAN : mrca ρ T' A ⊆ mrca ρ T' N := by
      rcases mrca_nested hAne hNne (fun hd =>
        Finset.disjoint_left.mp hd (subset_mrca haA) haN) with hc | hc
      · exact hc
      · obtain ⟨w, hw⟩ := hNne
        exact absurd (hc (subset_mrca hw)) (Finset.disjoint_left.mp h' · hw |>.elim)
    have hstrictAN : mrca ρ T' A ⊂ mrca ρ T' N := by
      refine lt_of_le_of_ne hsubAN fun he => ?_
      obtain ⟨w, hw⟩ := hNne
      exact Finset.disjoint_left.mp h' (he ▸ subset_mrca hw) hw
    have hcard := hminN hstrictAN
    have hmeet : ¬ Disjoint (mrca ρ T' Lj) (mrca ρ T' N) := by
      obtain ⟨b, hb⟩ := hAne
      exact fun hd => Finset.disjoint_left.mp hd (hstrict.le (subset_mrca hb))
        (hsubAN (subset_mrca hb))
    rcases mrca_nested hLjne hNne hmeet with hc | hc
    · obtain ⟨w, hw⟩ := hLjne
      exact Finset.disjoint_left.mp h (hc (subset_mrca hw)) hw
    · have hne : mrca ρ T' Lj ≠ mrca ρ T' N := by
        intro he
        obtain ⟨w, hw⟩ := hLjne
        exact Finset.disjoint_left.mp h (he ▸ subset_mrca hw) hw
      exact absurd (Finset.eq_of_subset_of_card_le hc hcard).symm hne
  · exact Or.inr (Finset.disjoint_union_right.mpr ⟨h', h⟩)

/-- Restricting a hierarchy to its own ground set changes nothing. -/
private theorem restr_self {α : Type} [DecidableEq α] {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) : restr H S = H := by
  ext C
  rw [mem_restr]
  constructor
  · rintro ⟨-, D, hD, rfl⟩
    rwa [Finset.inter_eq_left.mpr (hH.2.1 D hD).2]
  · intro hC
    exact ⟨(hH.2.1 C hC).1.ne_empty, C, hC, Finset.inter_eq_left.mpr (hH.2.1 C hC).2⟩

/-- Isomorphic trees with a taxon besides the root are reached from each other by any number of rSPR
operations. -/
private theorem rsprReachIn_of_iso {ρ : Y} {T T' : UnrootedBinaryTree Y} {x : Y} (hx : x ≠ ρ)
    (hiso : T.Iso T') : ∀ k : ℕ, RSPRReachIn ρ k T T' := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => T, rfl, by simpa using hiso, fun i => i.elim0⟩
  | succ k ih => exact rsprReachIn_cons (isRSPRStep_refl T hx) ih

/-- Trees whose rooted restrictions agree on all taxa are isomorphic. -/
private theorem iso_of_rootedRestrictionsAgree_univ {ρ : Y} {T T' : UnrootedBinaryTree Y}
    (h : RootedRestrictionsAgree ρ T T' Finset.univ) : T.Iso T' := by
  refine iso_of_clusterSet_eq ρ ?_
  have hT := isBinaryHierarchy_clusterSet T ρ
  have hT' := isBinaryHierarchy_clusterSet T' ρ
  have := (rootedRestrictionsAgree_iff ρ T T' Finset.univ).mp h
  rwa [restr_self hT, restr_self hT'] at this

/-- **Every agreement forest yields a sequence of rSPR operations.** -/
private theorem exists_reach_of_af {ρ : Y} : ∀ (k : ℕ) {T T' : UnrootedBinaryTree Y}
    (F : Finpartition (Finset.univ : Finset Y)), IsRootedAgreementForest ρ T T' F →
      F.parts.card = k + 1 → RSPRReachIn ρ k T T' := by
  intro k
  induction k with
  | zero =>
    intro T T' F hF hcard
    obtain ⟨L, hL⟩ := Finset.card_eq_one.mp hcard
    have hLuniv : L = Finset.univ := by
      have := F.sup_parts
      rw [hL, Finset.sup_singleton] at this
      exact this
    exact ⟨fun _ => T, rfl, by
      simpa using iso_of_rootedRestrictionsAgree_univ
        (hLuniv ▸ hF.1 L (by rw [hL]; exact Finset.mem_singleton_self L)), fun i => i.elim0⟩
  | succ k ih =>
    intro T T' F hF hcard
    obtain ⟨Pρ, hPρ, hρPρ⟩ := F.exists_mem (Finset.mem_univ ρ)
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (show 1 < F.parts.card by omega)
    obtain ⟨L₁, hL₁, hL₁Pρ⟩ : ∃ L ∈ F.parts, L ≠ Pρ := by
      by_cases h : a₀ = Pρ
      · exact ⟨b₀, hb₀, fun hc => hab₀ (h.trans hc.symm)⟩
      · exact ⟨a₀, ha₀, h⟩
    obtain ⟨A, hAp, hAPρ, hAcl⟩ := exists_prunable_part hF hPρ hρPρ hL₁ hL₁Pρ
    have hρA : ρ ∉ A := fun hc => hAPρ (F.eq_of_mem_parts hAp hPρ hc hρPρ)
    have hAne : A.Nonempty := part_nonempty hAp
    have hAerase : A.erase ρ = A := Finset.erase_eq_of_notMem hρA
    have hAagree : restr (clusterSet T ρ) A = restr (clusterSet T' ρ) A := by
      have := (rootedRestrictionsAgree_iff ρ T T' A).mp (hF.1 A hAp)
      rwa [hAerase] at this
    have hxρ : ∃ x : Y, x ≠ ρ := by
      obtain ⟨x, hx⟩ := hAne
      exact ⟨x, fun h => hρA (h ▸ hx)⟩
    obtain ⟨x, hxne⟩ := hxρ
    by_cases hAS : A = Finset.univ.erase ρ
    · -- the pruned part is everything but the root: the trees already agree
      refine rsprReachIn_of_iso hxne (iso_of_clusterSet_eq ρ ?_) (k + 1)
      have h1 := hAagree
      rw [hAS, restr_self (isBinaryHierarchy_clusterSet T ρ),
        restr_self (isBinaryHierarchy_clusterSet T' ρ)] at h1
      exact h1
    · -- choose the part of `T'` just above `A`
      have hminA : mrca ρ T' A ⊂ mrca ρ T' Pρ := by
        rw [mrca_of_mem hρPρ]
        refine lt_of_le_of_ne (Finset.subset_univ _) fun he => ?_
        have := mrca_card_lt (T' := T') hAne hρA
        rw [he] at this
        omega
      obtain ⟨Lj, hLj𝒥, hLjmin⟩ := Finset.exists_min_image
        (F.parts.filter (fun L => mrca ρ T' A ⊂ mrca ρ T' L))
        (fun L => (mrca ρ T' L).card) ⟨Pρ, Finset.mem_filter.mpr ⟨hPρ, hminA⟩⟩
      obtain ⟨hLjp, hstrict⟩ := Finset.mem_filter.mp hLj𝒥
      have hALj : A ≠ Lj := fun he => absurd (he ▸ hstrict) (lt_irrefl _)
      have hLjne : Lj.Nonempty := part_nonempty hLjp
      have hdisjALj : Disjoint A Lj := F.disjoint hAp hLjp hALj
      have hLjagree : restr (clusterSet T ρ) (Lj.erase ρ) =
          restr (clusterSet T' ρ) (Lj.erase ρ) :=
        (rootedRestrictionsAgree_iff ρ T T' Lj).mp (hF.1 Lj hLjp)
      have hM' : Disjoint (mrca ρ T' A) Lj := by
        rcases (disjoint_spanVerts_iff_mrca (ρ := ρ) hAne hLjne).mp
          (hF.2 A hAp Lj hLjp hALj).2 with h | h
        · exact h
        · obtain ⟨a, ha⟩ := hAne
          exact absurd (hstrict.le (subset_mrca ha)) (Finset.disjoint_left.mp h · ha |>.elim)
      obtain ⟨T₁, hstep, hAcl₁, hrA, hrSA, hrW, hsep⟩ :
          ∃ T₁ : UnrootedBinaryTree Y, IsRSPRStep ρ T T₁ ∧ A ∈ clusterSet T₁ ρ ∧
            restr (clusterSet T₁ ρ) A = restr (clusterSet T ρ) A ∧
            restr (clusterSet T₁ ρ) (Finset.univ.erase ρ \ A) =
              restr (clusterSet T ρ) (Finset.univ.erase ρ \ A) ∧
            restr (clusterSet T₁ ρ) ((A ∪ Lj).erase ρ) =
              restr (clusterSet T' ρ) ((A ∪ Lj).erase ρ) ∧
            ∀ N ∈ F.parts, N ≠ A → N ≠ Lj →
              Disjoint (spanVerts T₁ N) (spanVerts T₁ (A ∪ Lj)) := by
        by_cases hLj' : (Lj.erase ρ).Nonempty
        · obtain ⟨T₁, hstep, h1, h2, h3, h4, h5⟩ :=
            exists_step_merge hρA hAne hAcl hAS hAagree hLjagree hLj' hdisjALj hM'
          exact ⟨T₁, hstep, h1, h2, h3, h4, fun N hN hNA hNLj =>
            h5 N (part_nonempty hN) (F.disjoint hN hAp hNA)
              (hF.2 N hN Lj hLjp hNLj).1⟩
        · have hLjeq : Lj.erase ρ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLj'
          have hρLj : ρ ∈ Lj := by
            obtain ⟨z, hz⟩ := hLjne
            by_cases hzρ : z = ρ
            · exact hzρ ▸ hz
            · exact absurd (Finset.mem_erase.mpr ⟨hzρ, hz⟩) (by rw [hLjeq]; simp)
          have hLjρ : Lj = {ρ} := by
            refine Finset.Subset.antisymm (fun w hw => ?_) (Finset.singleton_subset_iff.mpr hρLj)
            rw [Finset.mem_singleton]
            by_contra hwρ
            exact absurd (Finset.mem_erase.mpr ⟨hwρ, hw⟩) (by rw [hLjeq]; simp)
          subst hLjρ
          obtain ⟨T₁, hstep, h1, h2, h3, h4, h5⟩ :=
            exists_step_merge_root hρA hAcl hAS hAagree
          exact ⟨T₁, hstep, h1, h2, h3, h4, fun N hN hNA hNLj =>
            h5 N (part_nonempty hN) (fun hc => hNLj (F.eq_of_mem_parts hN hPρ hc hρPρ ▸
              (by
                have : Pρ = {ρ} := F.eq_of_mem_parts hPρ hLjp hρPρ (Finset.mem_singleton_self ρ)
                exact this)))
              (F.disjoint hN hAp hNA)⟩
      refine rsprReachIn_cons hstep (ih (mergedPartition F hAp hLjp hALj) ⟨?_, ?_⟩ ?_)
      · intro M hM
        rcases mem_mergeAt.mp hM with rfl | ⟨hMp, hMA, hMLj⟩
        · rw [rootedRestrictionsAgree_iff, hrW]
        · have hMsub : M.erase ρ ⊆ Finset.univ.erase ρ \ A := by
            intro z hz
            obtain ⟨hzρ, hzM⟩ := Finset.mem_erase.mp hz
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzρ, Finset.mem_univ z⟩,
              fun hzA => Finset.disjoint_left.mp (F.disjoint hMp hAp hMA) hzM hzA⟩
          rw [rootedRestrictionsAgree_iff, ← restr_restr (H := clusterSet T₁ ρ) hMsub, hrSA,
            restr_restr hMsub]
          exact (rootedRestrictionsAgree_iff ρ T T' M).mp (hF.1 M hMp)
      · intro M hM N hN hMN
        have hAT : A ∈ edgeSplits T := mem_edgeSplits_of_mem_clusterSet hAcl
        have hAT₁ : A ∈ edgeSplits T₁ := mem_edgeSplits_of_mem_clusterSet hAcl₁
        have hAρ' : RootedRestrictionsAgree ρ T₁ T (insert ρ A) := by
          rw [rootedRestrictionsAgree_iff, Finset.erase_insert hρA, hrA]
        have hAc' : RootedRestrictionsAgree ρ T₁ T Aᶜ := by
          rw [rootedRestrictionsAgree_iff, compl_erase ρ, hrSA]
        have hmerged : ∀ P ∈ F.parts, P ≠ A → P ≠ Lj →
            Disjoint (spanVerts T' (A ∪ Lj)) (spanVerts T' P) := by
          intro P hP hPA hPLj
          refine disjoint_spanVerts_merged hρA hAne hLjne (part_nonempty hP) hstrict ?_ ?_ ?_
          · intro hlt
            exact hLjmin P (Finset.mem_filter.mpr ⟨hP, hlt⟩)
          · exact (disjoint_spanVerts_iff_mrca (ρ := ρ) hLjne (part_nonempty hP)).mp
              (hF.2 Lj hLjp P hP (Ne.symm hPLj)).2
          · exact (disjoint_spanVerts_iff_mrca (ρ := ρ) hAne (part_nonempty hP)).mp
              (hF.2 A hAp P hP (Ne.symm hPA)).2
        rcases mem_mergeAt.mp hM with rfl | ⟨hMp, hMA, hMLj⟩ <;>
          rcases mem_mergeAt.mp hN with rfl | ⟨hNp, hNA, hNLj⟩
        · exact absurd rfl hMN
        · exact ⟨(hsep N hNp hNA hNLj).symm, hmerged N hNp hNA hNLj⟩
        · exact ⟨hsep M hMp hMA hMLj, (hmerged M hMp hMA hMLj).symm⟩
        · refine ⟨disjoint_spanVerts_of_step (T := T₁) (T₁ := T) hρA hAT₁ hAT hAρ' hAc'
            (part_nonempty hMp) (part_nonempty hNp)
            (Or.inr (F.disjoint hMp hAp hMA)) (Or.inr (F.disjoint hNp hAp hNA))
            (hF.2 M hMp N hNp hMN).1, (hF.2 M hMp N hNp hMN).2⟩
      · have := card_mergeAt hAp hLjp hALj
        rw [show (mergedPartition F hAp hLjp hALj).parts = mergeAt F A Lj from rfl]
        omega

end DirectionB

/-! ### The theorem -/

section Main

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **rSPR distance equals the maximum agreement forest number** (Bordewich and Semple 2005,
Theorem 2.1): for rooted binary phylogenetic trees `T` and `T'` on the same taxa, given as
`ρ`-augmented unrooted binary trees, `d_rSPR(T, T') = m(T, T')`.

Source: Bordewich and Semple (2005), Theorem 2.1. -/
public theorem rsprDist_eq_rootedMafNumber (ρ : Y) (T T' : UnrootedBinaryTree Y) :
    rsprDist ρ T T' = rootedMafNumber ρ T T' := by
  obtain ⟨F, hF, hcard⟩ := rootedMafNumber_mem ρ T T'
  have hreach : RSPRReachIn ρ (rootedMafNumber ρ T T') T T' :=
    exists_reach_of_af _ F hF hcard
  have hle₁ : rsprDist ρ T T' ≤ rootedMafNumber ρ T T' := Nat.sInf_le hreach
  have hne : {k | RSPRReachIn ρ k T T'}.Nonempty := ⟨_, hreach⟩
  have hmem : RSPRReachIn ρ (rsprDist ρ T T') T T' := Nat.sInf_mem hne
  have hle₂ : rootedMafNumber ρ T T' ≤ rsprDist ρ T T' := rootedMafNumber_le_of_reach _ hmem
  omega

end Main

end WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
