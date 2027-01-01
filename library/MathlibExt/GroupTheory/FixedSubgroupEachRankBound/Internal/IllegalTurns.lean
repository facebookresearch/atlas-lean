/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Directions
import Mathlib.Data.Set.Finite.Powerset

/-!
# Illegal turns of paths and their images

The cut image of a path leads from a vertex on the image of its first edge to a vertex on the image
of its last edge. Under a train track map it has at most as many illegal turns as the path. It has
fewer if an inner vertex `z` of the path is mapped to an inner vertex of the cut image with a legal
turn there, and if the image of an edge between `z` and an end of the path, but not at `z`, also
passes the image of `z`.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] {T : Tree G V J}

-- Two vertices that the same edges separate from a third one are equal.
public theorem eq_of_sep_eq {p z z' : V} (h : T.sep p z = T.sep p z') : z = z' := by
  apply T.eq_of_sep_eq_empty
  ext e
  have h1 : e ∈ T.sep p z ↔ e ∈ T.sep p z' := by rw [h]
  simp only [mem_sep] at h1
  simp only [mem_sep, Set.mem_empty_iff_false, iff_false, not_not]
  cases h2 : T.sd e p <;> cases h3 : T.sd e z <;> cases h4 : T.sd e z' <;> simp_all

-- There are finitely many vertices on a path.
public theorem finite_btw (T : Tree G V J) (p q : V) : {z | T.Btw p z q}.Finite :=
  Set.Finite.of_injOn (f := fun z => T.sep p z) (t := {s | s ⊆ T.sep p q}) (fun _ hz => hz)
    (fun _ _ _ _ h => T.eq_of_sep_eq h) (T.sep_finite p q).finite_subsets

-- A vertex on the last part of a path is on the path.
public theorem Btw.trans_right {x u v y : V} (h : T.Btw x u y) (h' : T.Btw u v y) :
    T.Btw x v y := (h.symm.trans_left h'.symm).symm

-- Two vertices each of which is on the path to the other one are equal.
public theorem Btw.antisymm {x u v : V} (h : T.Btw x u v) (h' : T.Btw x v u) : u = v :=
  T.eq_of_sep_eq (Set.Subset.antisymm h h')

-- The first edge of a path ends on the path.
public theorem Joins.btw_of_dir {a : G × J} {x p y : V} (h : T.Joins a x p) (ha : T.Dir x y a) :
    T.Btw x p y := by
  unfold Btw; rw [h.sep, Set.singleton_subset_iff]; exact ha.2

-- An inner vertex of a first part of a path is an inner vertex of the path.
public theorem Inner.extend_right {p z v q : V} (h : T.Inner p z v) (hv : T.Btw p v q) :
    T.Inner p z q ∧ T.Btw z v q := by
  have h1 := hv.right_of_left h.1
  refine ⟨⟨hv.trans_left h.1, h.2.1, ?_⟩, h1⟩
  rintro rfl
  exact h.2.2 h1.eq_of_self.symm

-- An inner vertex of a last part of a path is an inner vertex of the path.
public theorem Inner.extend_left {p v z q : V} (h : T.Inner v z q) (hv : T.Btw p v q) :
    T.Inner p z q ∧ T.Btw p v z := by
  have := h.symm.extend_right hv.symm
  exact ⟨this.1.symm, this.2.symm⟩

end Tree

namespace Rep

variable {α : G ≃* G} {J : Type} {r : Rep α J}

/-- The turn of the path from `p` to `q` at `z` is legal. -/
@[expose] public def LegalAt (r : Rep α J) (p z q : r.V) : Prop :=
  ∀ a b, r.T.Dir z p a → r.T.Dir z q b → r.LegalTurn z a b

private theorem LegalAt.symm {p z q : r.V} (h : r.LegalAt p z q) : r.LegalAt q z p :=
  fun a b ha hb => (h b a hb ha).symm

/-- The vertices strictly inside the path from `p` to `q` at which its turn is illegal. -/
@[expose] public def Ill (r : Rep α J) (p q : r.V) : Set r.V :=
  {z | r.T.Inner p z q ∧ ¬ r.LegalAt p z q}

/-- The number of illegal turns of a path. -/
@[expose] public noncomputable def ill (r : Rep α J) (p q : r.V) : ℕ := (r.Ill p q).ncard

private theorem ill_finite (p q : r.V) : (r.Ill p q).Finite :=
  (r.T.finite_btw p q).subset fun _ hz => hz.1.1

private theorem Ill_symm (p q : r.V) : r.Ill p q = r.Ill q p := by
  ext z
  exact ⟨fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩, fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩

-- The number of illegal turns of a path does not depend on its orientation.
public theorem ill_symm (p q : r.V) : r.ill p q = r.ill q p := by rw [ill, ill, Ill_symm]

-- A path is legal if and only if it has no illegal turn.
public theorem legalPath_iff {p q : r.V} : r.LegalPath p q ↔ r.Ill p q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h z ⟨hz, hz'⟩
    exact hz' fun a b ha hb => h z a b hz.1 ha.1 hb.1 ha.2 hb.2
  · intro h z a b hz ha hb ha' hb'
    by_contra hcon
    exact h z ⟨⟨hz, Tree.Dir.ne ⟨ha, ha'⟩, Tree.Dir.ne ⟨hb, hb'⟩⟩, fun h' =>
      hcon (h' a b ⟨ha, ha'⟩ ⟨hb, hb'⟩)⟩

-- A path is legal if and only if the number of its illegal turns is zero.
public theorem ill_eq_zero {p q : r.V} : r.ill p q = 0 ↔ r.LegalPath p q := by
  rw [ill, Set.ncard_eq_zero (ill_finite p q), legalPath_iff]

private theorem LegalAt.congr {p z q p' q' : r.V} (h : r.LegalAt p z q) (hp : r.T.Btw z p p')
    (hq : r.T.Btw z q q') (hpz : p ≠ z) (hqz : q ≠ z) : r.LegalAt p' z q' :=
  fun a b ha hb => h a b (ha.of_btw hp hpz) (hb.of_btw hq hqz)

private theorem LegalAt.congr' {p z q p' q' : r.V} (h : r.LegalAt p' z q') (hp : r.T.Btw z p p')
    (hq : r.T.Btw z q q') : r.LegalAt p z q :=
  fun a b ha hb => h a b (ha.to_btw hp) (hb.to_btw hq)

-- The illegal turns of an initial part of a path are illegal turns of the path.
private theorem Ill_left {p v q : r.V} (hv : r.T.Btw p v q) : r.Ill p v ⊆ r.Ill p q := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨h1, h2⟩ := hz.extend_right hv
  exact ⟨h1, fun h => hz' (h.congr' (Tree.btw_right _ _) h2)⟩

private theorem Ill_right {p v q : r.V} (hv : r.T.Btw p v q) : r.Ill v q ⊆ r.Ill p q := by
  rw [Ill_symm v q, Ill_symm p q]; exact Ill_left hv.symm

private theorem Ill_disjoint {p v q : r.V} (hv : r.T.Btw p v q) :
    Disjoint (r.Ill p v) (r.Ill v q) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz, -⟩ ⟨hz', -⟩
  have h1 := hv.right_of_left hz.1
  exact hz.2.2 (hz'.1.symm.antisymm h1.symm)

private theorem ill_add_le {p v q : r.V} (hv : r.T.Btw p v q) :
    r.ill p v + r.ill v q ≤ r.ill p q := by
  rw [ill, ill, ← Set.ncard_union_eq (Ill_disjoint hv) (ill_finite _ _) (ill_finite _ _)]
  exact Set.ncard_le_ncard (Set.union_subset (Ill_left hv) (Ill_right hv)) (ill_finite _ _)

private theorem ill_add_one_le {p v q : r.V} (hv : v ∈ r.Ill p q) :
    r.ill p v + 1 + r.ill v q ≤ r.ill p q := by
  have hb := hv.1.1
  have h1 : v ∉ r.Ill p v ∪ r.Ill v q := by
    rintro (h | h)
    · exact h.1.2.2 rfl
    · exact h.1.2.1 rfl
  have h2 := Set.ncard_insert_of_notMem h1 ((ill_finite _ _).union (ill_finite _ _))
  rw [Set.ncard_union_eq (Ill_disjoint hb) (ill_finite _ _) (ill_finite _ _)] at h2
  have h3 := Set.ncard_le_ncard (Set.insert_subset hv (Set.union_subset (Ill_left hb)
    (Ill_right hb))) (ill_finite p q)
  rw [h2] at h3
  unfold ill
  omega

-- If a path has a legal turn at an inner vertex, it has at most as many illegal turns as its two
-- parts at this vertex together.
private theorem ill_le_of_legalAt {p v q : r.V} (hv : r.T.Inner p v q) (h : r.LegalAt p v q) :
    r.ill p q ≤ r.ill p v + r.ill v q := by
  have hsub : r.Ill p q ⊆ r.Ill p v ∪ r.Ill v q := by
    rintro z ⟨hz, hz'⟩
    have hzv : z ≠ v := by rintro rfl; exact hz' h
    rcases Tree.btw_total hz.1 hv.1 with h1 | h1
    · left
      have h2 := hv.1.right_of_left h1
      exact ⟨⟨h1, hz.2.1, hzv⟩, fun h3 => hz' (h3.congr (Tree.btw_right _ _) h2
        hz.2.1.symm hzv.symm)⟩
    · right
      have h2 := hz.1.right_of_left h1
      exact ⟨⟨h2, hzv, hz.2.2⟩, fun h3 => hz' (h3.congr h1.symm (Tree.btw_right _ _)
        hzv.symm hz.2.2.symm)⟩
  exact (Set.ncard_le_ncard hsub ((ill_finite _ _).union (ill_finite _ _))).trans
    (Set.ncard_union_le _ _)

-- The number of illegal turns satisfies a triangle inequality up to one turn.
private theorem ill_triangle (a b c : r.V) : r.ill a c ≤ r.ill a b + 1 + r.ill b c := by
  classical
  let E : Set r.V := r.Ill a c \ (r.Ill a b ∪ r.Ill b c)
  have hE : ∀ z ∈ E, z = b ∨ ∀ x y z', r.T.Dir z a x → r.T.Dir z c y → r.T.Dir z b z' →
      z' ≠ x ∧ z' ≠ y := by
    rintro z ⟨⟨hz, hz'⟩, hz''⟩
    by_cases hzb : z = b
    · exact Or.inl hzb
    right
    intro x y d hx hy hd
    have hxy := hx.ne_of_btw hy hz.1
    constructor
    · rintro rfl
      refine hz'' (Or.inr ⟨(Tree.inner_iff hd hy).2 hxy, fun h => hz' fun x' y' hx' hy' => ?_⟩)
      rw [hx'.unique hx]; exact h d y' hd hy'
    · rintro rfl
      refine hz'' (Or.inl ⟨(Tree.inner_iff hx hd).2 hxy, fun h => hz' fun x' y' hx' hy' => ?_⟩)
      rw [hy'.unique hy]; exact h x' d hx' hd
  -- `E` has at most one element
  have hbtw : ∀ z ∈ E, ∀ z' ∈ E, r.T.Btw a z z' → r.T.Btw b z z' ∧ r.T.Btw b z' z := by
    intro z hz z' hz' hzz'
    by_cases hne : z = z'
    · subst hne; exact ⟨Tree.btw_right _ _, Tree.btw_right _ _⟩
    have hzc := hz.1.1
    have hz'c := hz'.1.1
    have h1 : r.T.Btw z z' c := hz'c.1.right_of_left hzz'
    obtain ⟨d, hd⟩ := r.T.exists_dir hne
    obtain ⟨d', hd'⟩ := r.T.exists_dir (Ne.symm hne)
    obtain ⟨x, hx⟩ := r.T.exists_dir hzc.2.1
    obtain ⟨x', hx'⟩ := r.T.exists_dir hz'c.2.1
    obtain ⟨y', hy'⟩ := r.T.exists_dir hz'c.2.2
    constructor
    · rcases hE z hz with rfl | h
      · exact Tree.btw_left _ _
      · by_cases hzb : z = b
        · subst hzb; exact Tree.btw_left _ _
        obtain ⟨e, he⟩ := r.T.exists_dir hzb
        exact Tree.btw_of_first_ne he.1 hd.1 he.2 hd.2 (h x d e hx (hd.to_btw h1) he).2
    · rcases hE z' hz' with rfl | h
      · exact Tree.btw_left _ _
      · by_cases hzb : z' = b
        · subst hzb; exact Tree.btw_left _ _
        obtain ⟨e, he⟩ := r.T.exists_dir hzb
        exact Tree.btw_of_first_ne he.1 hd'.1 he.2 hd'.2
          (h d' y' e (hd'.to_btw hzz'.symm) hy' he).1
  have hsub : E.Subsingleton := by
    intro z hz z' hz'
    rcases Tree.btw_total hz.1.1.1 hz'.1.1.1 with h | h
    · exact (hbtw z hz z' hz' h).1.antisymm (hbtw z hz z' hz' h).2
    · exact (hbtw z' hz' z hz h).2.antisymm (hbtw z' hz' z hz h).1
  have h1 : r.Ill a c ⊆ (r.Ill a b ∪ r.Ill b c) ∪ E := by
    intro z hz
    by_cases h : z ∈ r.Ill a b ∪ r.Ill b c
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have h2 : E.Finite := (ill_finite a c).subset Set.sdiff_subset
  have h3 := (Set.ncard_le_ncard h1 (((ill_finite _ _).union (ill_finite _ _)).union h2)).trans
    (Set.ncard_union_le _ _)
  have := h2.to_subtype
  have h4 : E.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.2 hsub
  have h5 := Set.ncard_union_le (r.Ill a b) (r.Ill b c)
  unfold ill
  omega

/-- The map sends every edge to a nondegenerate legal path. -/
public structure IsTrainTrack (r : Rep α J) : Prop where
  legal : ∀ {e : G × J} {x y : r.V}, r.T.Joins e x y → r.LegalPath (r.f x) (r.f y)
  ne : ∀ {e : G × J} {x y : r.V}, r.T.Joins e x y → r.f x ≠ r.f y

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

private theorem exists_der {e : G × J} {x : r.V} (he : r.T.At e x) : ∃ d, r.Der x e d := by
  obtain ⟨y, hy⟩ := he.exists_joins
  obtain ⟨d, hd, hd'⟩ := r.T.exists_first (h.ne hy)
  exact ⟨d, y, hy, hd, hd'⟩

-- A train track map sends a legal path to a legal path that starts with the derivative of the first
-- edge.
public theorem map {x y : r.V} (hxy : r.LegalPath x y) :
    r.LegalPath (r.f x) (r.f y) ∧
      ∀ a d, r.T.Dir x y a → r.Der x a d → r.T.Dir (r.f x) (r.f y) d := by
  revert hxy
  refine r.path_induction r.T y (fun x => r.LegalPath x y → r.LegalPath (r.f x) (r.f y) ∧
      ∀ a d, r.T.Dir x y a → r.Der x a d → r.T.Dir (r.f x) (r.f y) d) ?_ ?_ x
  · intro _
    exact ⟨legalPath_iff.2 (Set.eq_empty_iff_forall_notMem.2 fun z hz =>
      hz.1.2.1 hz.1.1.eq_of_self), fun a d ha => (ha.ne rfl).elim⟩
  · intro x x' a hxx' ha ih hxy
    have hax : r.T.Dir x y a := ⟨hxx'.at_left, ha⟩
    have hbtw : r.T.Btw x x' y := hxx'.btw_of_dir hax
    obtain ⟨ih1, ih2⟩ := ih (hxy.sub_right hbtw)
    have hderx : ∀ d, r.Der x a d → r.T.Dir (r.f x) (r.f x') d := by
      rintro d ⟨z, hz, hd0, hd⟩
      rw [hz.right_unique hxx'] at hd
      exact ⟨hd0, hd⟩
    by_cases hx'y : x' = y
    · subst hx'y
      refine ⟨h.legal hxx', fun a' d ha' hd => ?_⟩
      rw [ha'.unique hax] at hd; exact hderx d hd
    obtain ⟨b, hb⟩ := r.T.exists_dir hx'y
    have hax' : r.T.Dir x' x a := ⟨hxx'.symm.at_left, by rw [hxx'.symm.sep]; rfl⟩
    have hturn : r.LegalTurn x' a b := hxy x' a b hbtw hax'.1 hb.1 hax'.2 hb.2
    obtain ⟨d₁, hd₁⟩ := h.exists_der hxx'.symm.at_left
    obtain ⟨d₂, hd₂⟩ := h.exists_der hb.1
    have hleg := hturn.der hd₁ hd₂
    have h1 : r.T.Dir (r.f x') (r.f x) d₁ := by
      obtain ⟨z, hz, hd0, hd⟩ := hd₁
      rw [hz.right_unique hxx'.symm] at hd
      exact ⟨hd0, hd⟩
    have h2 := ih2 b d₂ hb hd₂
    have hB : r.T.Btw (r.f x) (r.f x') (r.f y) :=
      Tree.btw_of_first_ne h1.1 h2.1 h1.2 h2.2 hleg.ne
    refine ⟨(LegalPath.append (h.legal hxx') ih1 fun a' b' ha' hb' ha'' hb'' => ?_).2,
      fun a' d ha' hd => ?_⟩
    · rw [r.T.first_unique ha' h1.1 ha'' h1.2, r.T.first_unique hb' h2.1 hb'' h2.2]
      exact hleg
    · rw [ha'.unique hax] at hd
      exact (hderx d hd).to_btw hB

-- A train track map sends the ends of a legal path between different vertices to different
-- vertices.
public theorem f_ne {x y : r.V} (hxy : r.LegalPath x y) (hne : x ≠ y) : r.f x ≠ r.f y := by
  obtain ⟨a, ha⟩ := r.T.exists_dir hne
  obtain ⟨d, hd⟩ := h.exists_der ha.1
  exact ((h.map hxy).2 a d ha hd).ne

-- A train track map sends the vertices of a legal path into the path between the images of its
-- ends.
public theorem btw {x u y : r.V} (hxy : r.LegalPath x y) (hu : r.T.Btw x u y) :
    r.T.Btw (r.f x) (r.f u) (r.f y) := by
  by_cases hux : u = x
  · subst hux; exact Tree.btw_left _ _
  by_cases huy : u = y
  · subst huy; exact Tree.btw_right _ _
  obtain ⟨a, ha⟩ := r.T.exists_dir hux
  obtain ⟨b, hb⟩ := r.T.exists_dir huy
  obtain ⟨d₁, hd₁⟩ := h.exists_der ha.1
  obtain ⟨d₂, hd₂⟩ := h.exists_der hb.1
  have h1 := (h.map (hxy.sub_left hu).symm).2 a d₁ ha hd₁
  have h2 := (h.map (hxy.sub_right hu)).2 b d₂ hb hd₂
  have h3 := (hxy u a b hu ha.1 hb.1 ha.2 hb.2).der hd₁ hd₂
  exact Tree.btw_of_first_ne h1.1 h2.1 h1.2 h2.2 h3.ne

end IsTrainTrack

-- Two vertices of a legal path are joined by a legal path.
public theorem LegalPath.sub {x y s t : r.V} (h : r.LegalPath x y) (hs : r.T.Btw x s y)
    (ht : r.T.Btw x t y) : r.LegalPath s t := by
  rcases Tree.btw_total hs ht with h1 | h1
  · exact (h.sub_left ht).sub_right h1
  · exact ((h.sub_left hs).sub_right h1).symm

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

-- Under a train track map, the path from a vertex on the image of the first edge of a path to the
-- image of its last vertex has at most as many illegal turns as the path.
private theorem ill_image_le_left {p p₁ q s : r.V} {e : G × J} (he : r.T.Joins e p p₁)
    (hq : e ∈ r.T.sep p q) (hs : r.T.Btw (r.f p) s (r.f p₁)) :
    r.ill s (r.f q) ≤ r.ill p q := by
  generalize hn : r.ill p q = n
  induction n using Nat.strong_induction_on generalizing p p₁ q s e with
  | _ n ih =>
    have hpq : r.T.Btw p p₁ q := he.btw_of_dir ⟨he.at_left, hq⟩
    rcases Set.eq_empty_or_nonempty (r.Ill p q) with h0 | ⟨v, hv⟩
    · have hleg := legalPath_iff.2 h0
      have h1 : r.T.Btw (r.f p) s (r.f q) := (h.btw hleg hpq).trans_left hs
      rw [ill_eq_zero.2 ((h.map hleg).1.sub h1 (Tree.btw_right _ _))]
      exact Nat.zero_le _
    · have h1 := ill_add_one_le hv
      have hev : e ∈ r.T.sep p v :=
        Tree.first_of_subset he.at_left hq hv.1.2.1 hv.1.1
      obtain ⟨b, hb⟩ := r.T.exists_dir hv.1.2.2
      obtain ⟨v₁, hv₁⟩ := hb.1.exists_joins
      have h2 := ih _ (by omega) he hev hs rfl
      have h3 := ih _ (by omega) hv₁ hb.2 (Tree.btw_left (r.f v) (r.f v₁)) rfl
      have h4 := ill_triangle s (r.f v) (r.f q)
      omega

-- Under a train track map, the cut image of a path has at most as many illegal turns as the path.
public theorem ill_image_le {p p₁ q q₁ s t : r.V} {e e' : G × J} (he : r.T.Joins e p p₁)
    (hq : e ∈ r.T.sep p q) (hs : r.T.Btw (r.f p) s (r.f p₁)) (he' : r.T.Joins e' q q₁)
    (hp : e' ∈ r.T.sep q p) (ht : r.T.Btw (r.f q) t (r.f q₁)) : r.ill s t ≤ r.ill p q := by
  have hpq : r.T.Btw p p₁ q := he.btw_of_dir ⟨he.at_left, hq⟩
  have hqp : r.T.Btw q q₁ p := he'.btw_of_dir ⟨he'.at_left, hp⟩
  rcases Set.eq_empty_or_nonempty (r.Ill p q) with h0 | ⟨v, hv⟩
  · have hleg := legalPath_iff.2 h0
    have h1 : r.T.Btw (r.f p) s (r.f q) := (h.btw hleg hpq).trans_left hs
    have h2 : r.T.Btw (r.f q) t (r.f p) := (h.btw hleg.symm hqp).trans_left ht
    rw [ill_eq_zero.2 ((h.map hleg).1.sub h1 h2.symm)]
    exact Nat.zero_le _
  · have h1 := ill_add_one_le hv
    have h2 := h.ill_image_le_left he (Tree.first_of_subset he.at_left hq hv.1.2.1 hv.1.1) hs
    have h3 := h.ill_image_le_left he'
      (Tree.first_of_subset he'.at_left hp hv.1.2.2 hv.1.1.symm) ht
    have h4 := ill_triangle s (r.f v) t
    rw [ill_symm (r.f v) t] at h4
    rw [ill_symm q v] at h3
    omega

-- Let `z` be an inner vertex of the path from `x` to `y` which a train track map sends to an inner
-- vertex of the cut image with a legal turn there. If the image of an edge between `z` and `y`
-- which is not at `z` passes the image of `z`, then the cut image has fewer illegal turns than the
-- path.
public theorem ill_drop {x x₁ y y₁ s t z u u' : r.V} {e₀ e₁ e : G × J}
    (he₀ : r.T.Joins e₀ x x₁) (hx : e₀ ∈ r.T.sep x y) (hs : r.T.Btw (r.f x) s (r.f x₁))
    (he₁ : r.T.Joins e₁ y y₁) (hy : e₁ ∈ r.T.sep y x) (ht : r.T.Btw (r.f y) t (r.f y₁))
    (hz : r.T.Inner x z y) (he : r.T.Joins e u u') (hu : r.T.Btw z u u') (hu' : r.T.Btw u u' y)
    (huy : r.T.Btw z u y) (hu'y : r.T.Btw z u' y) (huz : u ≠ z)
    (hv : r.T.Btw (r.f u) (r.f z) (r.f u')) (hin : r.T.Inner s (r.f z) t)
    (hleg : r.LegalAt s (r.f z) t) : r.ill s t < r.ill x y := by
  have hee : e ∈ r.T.sep u y := hu' (by rw [he.sep]; rfl)
  have huy' : u ≠ y := by
    rintro rfl; rw [Tree.sep_self] at hee; exact hee
  have h1 := ill_le_of_legalAt hin hleg
  have h2 := h.ill_image_le_left he₀
    (Tree.first_of_subset he₀.at_left hx hz.2.1 hz.1) hs
  have h3 := h.ill_image_le he hee hv he₁ (Tree.first_of_subset he₁.at_left hy huy'
    (hz.1.trans_right huy).symm) ht
  have h4 := ill_add_le (r := r) hz.1
  have hnot : ¬ r.LegalPath z u' := by
    intro hl
    have h5 := h.btw hl hu
    have h6 : r.f u = r.f z := h5.symm.antisymm hv.symm
    exact h.f_ne (hl.sub_left hu) huz.symm h6.symm
  have h5 : r.ill z u' ≠ 0 := fun h0 => hnot (ill_eq_zero.1 h0)
  have h6 : Disjoint (r.Ill z u') (r.Ill u y) := by
    rw [Set.disjoint_left]
    rintro w ⟨hw, -⟩ ⟨hw', -⟩
    have h7 : r.T.Btw z w u := by
      rcases Tree.btw_total hw.1 hu with h8 | h8
      · exact h8
      · have h9 := hw.1.right_of_left h8
        unfold Tree.Btw at h9
        rw [he.sep, Set.subset_singleton_iff_eq] at h9
        rcases h9 with h10 | h10
        · rw [r.T.eq_of_sep_eq_empty h10]; exact Tree.btw_right _ _
        · exfalso
          rw [← he.sep] at h10
          exact hw.2.2 (Tree.eq_of_sep_eq h10)
    have h8 := huy.right_of_left h7
    exact hw'.2.1 (h8.symm.antisymm hw'.1.symm).symm
  have h7 := Set.ncard_le_ncard (Set.union_subset (Ill_left (r := r) hu'y) (Ill_right huy))
    (ill_finite z y)
  rw [Set.ncard_union_eq h6 (ill_finite _ _) (ill_finite _ _)] at h7
  unfold ill at *
  omega

end IsTrainTrack

end Rep

end MetaMathlibExt.FreeSplitting.Internal
