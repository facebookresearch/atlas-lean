/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeDirections
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IllegalTurns

/-!
# Images of edges and visits

The edges on the image of an edge, the derivative as a function, and the edges of a path whose
images visit the image of a vertex of the path.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] {T : Tree G V J}

-- An edge at a vertex joins it to its far end.
public theorem At.joins_far {e : G × J} {x : V} (h : T.At e x) : T.Joins e x (T.far x e) := by
  obtain ⟨y, hy⟩ := h.exists_joins
  rwa [far_eq hy.symm.at_left (by rw [hy.sep]; rfl)]

-- An edge of a path that does not pass `z` is seen from `z` in the direction of the start.
public theorem dirE_of_not_btw {z p q : V} {e : G × J} (h : ¬ T.Btw p z q)
    (he : e ∈ T.sep p q) : T.Dir z p (T.dirE z e) := by
  obtain ⟨u, u', hj, -, -, h1, h2⟩ := exists_ends he
  have hz : z ≠ p := by rintro rfl; exact h (btw_left _ _)
  obtain ⟨a, ha⟩ := T.exists_dir hz
  have key : ∀ t, T.Btw p t q → T.far z e = t → T.Dir z p (T.dirE z e) := by
    intro t ht ht'
    have h3 := dir_far (T := T) z e
    rw [ht'] at h3
    rwa [← ha.eq_of_not_btw h3 fun h4 => h (ht.trans_left h4)]
  rcases T.at_far z e with h3 | h3 <;> rcases hj with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact key u h1 (h3.symm.trans h4)
  · exact key u' h2 (h3.symm.trans h5)
  · exact key u' h2 (h3.symm.trans h5)
  · exact key u h1 (h3.symm.trans h4)

private theorem Dir.not_btw {z p q : V} {a : G × J} (ha : T.Dir z p a) (hb : T.Dir z q a) :
    ¬ T.Btw p z q := fun h => ha.ne_of_btw hb h rfl

-- An edge on the path from `x` to `y` leads farther away from `x`.
public theorem ends_far {x y : V} {e : G × J} (he : e ∈ T.sep x y) :
    ∃ u, T.Joins e u (T.far x e) ∧ T.Btw x u (T.far x e) ∧ T.Btw x (T.far x e) y ∧ T.Btw x u y ∧
      T.Btw u (T.far x e) y := by
  obtain ⟨u, u', hj, h1, h2, h3, h4⟩ := exists_ends he
  have h5 : T.far x e = u' :=
    far_eq hj.symm.at_left (by rw [h1.sep_eq]; exact Or.inr (by rw [hj.sep]; rfl))
  exact ⟨u, h5 ▸ hj, h5 ▸ h1, h5 ▸ h4, h3, h5 ▸ h2⟩

-- An edge at a vertex `w` is seen from other vertices in the direction of `w`.
public theorem dir_of_at {v w : V} {e : G × J} (hvw : v ≠ w) (he : T.At e w) :
    T.Dir v w (T.dirE v e) := by
  obtain ⟨u, hj, -, -, hu, -⟩ := ends_far (T.mem_sep_far v e)
  have h1 := dir_far (T := T) v e
  rcases eq_or_ne w (T.far v e) with h2 | h2
  · rwa [h2]
  · have h3 : w = u := by
      have h4 : T.Joins e (T.far v e) w := by
        obtain ⟨y, hy⟩ := he.exists_joins
        have h5 := T.at_far v e
        rcases hy with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rcases h5 with h8 | h8
        · exact (h2 (h6.symm.trans h8)).elim
        · exact Or.inr ⟨h8, h6⟩
        · exact Or.inl ⟨h8, h6⟩
        · exact (h2 (h6.symm.trans h8)).elim
      exact h4.right_unique hj.symm
    rw [← h3] at hu
    exact h1.of_btw hu hvw.symm

end Tree

namespace Rep

variable {α : G ≃* G} {J : Type} (r : Rep α J)

/-- The edges on the image of an edge. -/
@[expose] public def im (e : G × J) : Set (G × J) :=
  r.T.sep (r.f (r.T.src e)) (r.f (r.T.tgt e))

/-- The image of the edge `e` passes the vertex `z`. -/
@[expose] public def Vis (e : G × J) (z : r.V) : Prop :=
  r.T.Btw (r.f (r.T.src e)) z (r.f (r.T.tgt e))

variable {r}

-- The edges on the image of an edge separate the images of its ends.
public theorem im_eq {e : G × J} {x y : r.V} (h : r.T.Joins e x y) :
    r.im e = r.T.sep (r.f x) (r.f y) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rfl
  · rw [r.T.sep_comm]; rfl

-- The image of an edge passes `z` exactly when `z` is on the path between the images of its ends.
public theorem vis_iff {e : G × J} {x y z : r.V} (h : r.T.Joins e x y) :
    r.Vis e z ↔ r.T.Btw (r.f x) z (r.f y) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rfl
  · exact ⟨Tree.Btw.symm, Tree.Btw.symm⟩

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

-- A train track map sends the ends of an edge to different vertices.
public theorem ne_far {e : G × J} {x : r.V} (he : r.T.At e x) : r.f x ≠ r.f (r.T.far x e) :=
  h.ne he.joins_far

end IsTrainTrack

open Classical in
variable (r) in
/-- The first edge of the image of an edge at a vertex, or the edge itself if the images of its ends
agree. -/
public noncomputable def drv (x : r.V) (e : G × J) : G × J :=
  if hx : r.f x ≠ r.f (r.T.far x e) then (r.T.exists_dir hx).choose else e

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

-- Under a train track map, the derivative of an edge at a vertex is the direction of its image.
public theorem drv_dir {e : G × J} {x : r.V} (he : r.T.At e x) :
    r.T.Dir (r.f x) (r.f (r.T.far x e)) (r.drv x e) := by
  rw [drv, dite_eq_left (h.ne_far he)]
  exact (r.T.exists_dir (h.ne_far he)).choose_spec

private theorem drv_der {e : G × J} {x : r.V} (he : r.T.At e x) : r.Der x e (r.drv x e) :=
  ⟨_, he.joins_far, (h.drv_dir he).1, (h.drv_dir he).2⟩

-- Under a train track map, the derivative of an edge at a vertex is an edge at the image of the
-- vertex.
public theorem drv_at {e : G × J} {x : r.V} (he : r.T.At e x) : r.T.At (r.drv x e) (r.f x) :=
  (h.drv_dir he).1

-- Under a train track map, the derivative of an edge at one of its ends lies on the image of the
-- edge.
public theorem drv_mem {e : G × J} {x : r.V} (he : r.T.At e x) : r.drv x e ∈ r.im e := by
  rw [im_eq he.joins_far]; exact (h.drv_dir he).2

-- Under a train track map, the image of an end of an edge sees every edge on the image of this edge
-- in the direction of the derivative.
public theorem dirE_drv {e e' : G × J} {x : r.V} (he : r.T.At e x) (he' : e' ∈ r.im e) :
    r.T.dirE (r.f x) e' = r.drv x e :=
  Tree.dirE_of_mem (by rwa [im_eq he.joins_far] at he') (h.drv_dir he)

-- Under a train track map, the derivative of a legal turn is legal.
public theorem drv_legal {x : r.V} {a b : G × J} (ha : r.T.At a x) (hb : r.T.At b x)
    (hab : r.LegalTurn x a b) : r.LegalTurn (r.f x) (r.drv x a) (r.drv x b) :=
  hab.der (h.drv_der ha) (h.drv_der hb)

-- Under a train track map, a turn with a legal derivative is legal.
public theorem legal_of_drv {x : r.V} {a b : G × J} (ha : r.T.At a x) (hb : r.T.At b x)
    (hab : r.LegalTurn (r.f x) (r.drv x a) (r.drv x b)) : r.LegalTurn x a b := by
  intro k hk
  cases k with
  | zero =>
    have := hk a (by simp) b (by simp)
    subst this
    exact hab.ne rfl
  | succ k =>
    obtain ⟨I, hI, hI', hII⟩ := hk
    refine hab k (hI'.mono ?_)
    have key : ∀ e ∈ ({a, b} : Set (G × J)), r.T.At e x → r.drv x e ∈ I := by
      intro e he hex
      obtain ⟨d, hd, hd'⟩ := hII e he
      obtain ⟨y, hy, hy', hy''⟩ := hd'
      have : r.drv x e = d := by
        rw [← h.dirE_drv hex (by rw [im_eq hy]; exact hy'')]
        exact Tree.dirE_self hy'
      rwa [this]
    rintro e (rfl | rfl)
    · exact key _ (by simp) ha
    · exact key _ (by simp) hb

-- Let `a'` lie on the image of `a` under a train track map. If the direction of `a'` at `r.f z` is
-- not the derivative of the direction of `a` at `z`, then the image of some edge on the path from
-- `z` to the far end of `a`, other than its first edge, passes `r.f z`.
public theorem exists_visit {z : r.V} {a a' : G × J} (ha : a' ∈ r.im a)
    (hne : r.T.dirE (r.f z) a' ≠ r.drv z (r.T.dirE z a)) :
    ∃ c ∈ r.T.sep z (r.T.far z a), c ≠ r.T.dirE z a ∧ r.Vis c (r.f z) := by
  by_contra hcon
  push Not at hcon
  apply hne
  set A := r.T.dirE z a with hA
  have hAz : r.T.At A z := Tree.dirE_at z a
  set p := r.T.far z A with hp
  have hAd : r.T.Dir z (r.T.far z a) A := Tree.dir_far z a
  have hj : r.T.Joins A z p := hAz.joins_far
  have hzp : r.T.Btw z p (r.T.far z a) := hj.btw_of_dir hAd
  -- the image of no vertex after `p` is separated from the image of `p` by the image of `z`
  have key : ∀ q, r.T.Btw p q (r.T.far z a) → ¬ r.T.Btw (r.f p) (r.f z) (r.f q) := by
    intro q
    refine r.path_induction r.T p (fun q => r.T.Btw p q (r.T.far z a) →
      ¬ r.T.Btw (r.f p) (r.f z) (r.f q)) ?_ ?_ q
    · intro _ hb
      exact h.ne hj hb.eq_of_self
    · intro q q' c hc hcp ih hq
      have hq' : r.T.Btw p q' q := (hc.btw_of_dir ⟨hc.at_left, hcp⟩).symm
      have h1 := ih (hq.trans_left hq')
      have hcs : c ∈ r.T.sep z (r.T.far z a) := by
        rw [hzp.sep_eq]; exact Or.inr (hq (by rw [r.T.sep_comm]; exact hcp))
      have hcA : c ≠ A := by
        rintro rfl
        have h2 := hzp.disjoint
        refine Set.disjoint_left.1 h2 (by rw [hj.sep]; rfl) (hq ?_)
        rw [r.T.sep_comm]; exact hcp
      have h2 := hcon c hcs hcA
      rw [vis_iff hc.symm] at h2
      have hz1 : r.f z ≠ r.f p := h.ne hj
      have hz2 : r.f z ≠ r.f q' := by intro h'; apply h2; rw [h']; exact Tree.btw_left _ _
      have hz3 : r.f z ≠ r.f q := by intro h'; apply h2; rw [h']; exact Tree.btw_right _ _
      obtain ⟨d, hd⟩ := r.T.exists_dir hz1
      obtain ⟨d', hd'⟩ := r.T.exists_dir hz2
      obtain ⟨d'', hd''⟩ := r.T.exists_dir hz3
      have e1 := hd.eq_of_not_btw hd' h1
      have e2 := hd'.eq_of_not_btw hd'' h2
      subst e1; subst e2
      exact hd.not_btw hd''
  by_cases haA : a = A
  · rw [haA] at ha
    exact h.dirE_drv hAz ha
  · -- `a` is not at `z`
    have hends := Tree.ends_far (r.T.mem_sep_far z a)
    obtain ⟨u, hju, hu1, -, hu2, -⟩ := hends
    have hpu : r.T.Btw p u (r.T.far z a) := by
      have hzu : u ≠ z := by
        rintro rfl
        exact haA (hju.at_left |> Tree.dirE_self).symm
      have : r.T.Btw z p u := hj.btw_of_dir (hAd.of_btw hu2 hzu)
      exact hu2.right_of_left this
    have h1 := key u hpu
    have hav : ¬ r.Vis a (r.f z) := hcon a (r.T.mem_sep_far z a) haA
    rw [vis_iff hju] at hav
    rw [im_eq hju] at ha
    have h2 := Tree.dirE_of_not_btw hav ha
    have h3 := h.drv_dir hAz
    exact (h3.eq_of_not_btw h2 h1).symm

end IsTrainTrack

/-- The number of illegal turns strictly between two edges. -/
@[expose] public noncomputable def illE (r : Rep α J) (a b : G × J) : ℕ :=
  {v | v ∈ r.T.mid a b ∧ ¬ r.LegalTurn v (r.T.dirE v a) (r.T.dirE v b)}.ncard

-- The number of illegal turns between two edges is that of the path they span.
public theorem illE_eq {a b : G × J} {x y : r.V} (h1 : r.T.Dir x y a) (h2 : r.T.Dir y x b) :
    r.illE a b = r.ill x y := by
  unfold illE ill
  congr 1
  ext v
  constructor
  · rintro ⟨hv, hv'⟩
    have hin := (Tree.mid_iff h1 h2).1 hv
    obtain ⟨h3, h4⟩ := hin.dirs h1 h2
    exact ⟨hin, fun h => hv' (h _ _ h3 h4)⟩
  · rintro ⟨hv, hv'⟩
    obtain ⟨h3, h4⟩ := hv.dirs h1 h2
    exact ⟨(Tree.mid_iff h1 h2).2 hv, fun h => hv' fun a' b' ha' hb' => by
      rwa [ha'.unique h3, hb'.unique h4]⟩

-- The number of illegal turns between two edges does not depend on their order.
public theorem illE_comm (a b : G × J) : r.illE a b = r.illE b a := by
  obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
  rw [illE_eq h1 h2, illE_eq h2 h1, ill_symm]

-- An end of an edge of a path lies on the path.
public theorem btw_of_at {p q s : r.V} {e : G × J} (he : e ∈ r.T.sep p q) (hs : r.T.At e s) :
    r.T.Btw p s q := by
  obtain ⟨u, u', hj, -, -, h1, h2⟩ := Tree.exists_ends he
  rcases hs with h3 | h3 <;> rcases hj with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [← h3, h4]; exact h1
  · rw [← h3, h5]; exact h2
  · rw [← h3, h5]; exact h2
  · rw [← h3, h4]; exact h1

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

-- If `a'` and `b'` lie on the images of `a` and `b` under a train track map, there are at most as
-- many illegal turns between `a'` and `b'` as between `a` and `b`.
public theorem illE_image_le {a b a' b' : G × J} (ha : a' ∈ r.im a) (hb : b' ∈ r.im b) :
    r.illE a' b' ≤ r.illE a b := by
  obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
  obtain ⟨s, t, h3, h4⟩ := r.T.exists_window a' b'
  rw [illE_eq h1 h2, illE_eq h3 h4]
  rw [im_eq h1.1.joins_far] at ha
  rw [im_eq h2.1.joins_far] at hb
  exact h.ill_image_le h1.1.joins_far h1.2 (btw_of_at ha h3.1) h2.1.joins_far h2.2
    (btw_of_at hb h4.1)

-- Let `a'` and `b'` lie on the images of `a` and `b` under a train track map, and let `z` be a
-- vertex between `a` and `b` whose image has a legal turn between `a'` and `b'`. If the image of an
-- edge on the path from `z` to the far end of `b`, other than its first edge, passes the image of
-- `z`, then there are fewer illegal turns between `a'` and `b'` than between `a` and `b`.
public theorem illE_drop {a b a' b' c : G × J} {z : r.V} (ha : a' ∈ r.im a) (hb : b' ∈ r.im b)
    (hz : z ∈ r.T.mid a b) (hc : c ∈ r.T.sep z (r.T.far z b)) (hcB : c ≠ r.T.dirE z b)
    (hv : r.Vis c (r.f z))
    (hz' : r.LegalTurn (r.f z) (r.T.dirE (r.f z) a') (r.T.dirE (r.f z) b')) :
    r.illE a' b' < r.illE a b := by
  obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
  obtain ⟨s, t, h3, h4⟩ := r.T.exists_window a' b'
  rw [illE_eq h1 h2, illE_eq h3 h4]
  rw [im_eq h1.1.joins_far] at ha
  rw [im_eq h2.1.joins_far] at hb
  have hin := (Tree.mid_iff h1 h2).1 hz
  have hin' : r.T.Inner s (r.f z) t := (Tree.mid_iff h3 h4).1 (Tree.mem_mid.2 hz'.ne)
  obtain ⟨h5, h6⟩ := hin.dirs h1 h2
  obtain ⟨h7, h8⟩ := hin'.dirs h3 h4
  have hyv : r.T.far z b = y := by
    refine Tree.far_eq h2.1 ?_
    rw [r.T.sep_comm]; exact (h2.of_btw hin.1.symm hin.2.2).2
  rw [hyv] at hc
  obtain ⟨u, hj, hu1, hu2, hu3, hu4⟩ := Tree.ends_far hc
  have huz : u ≠ z := by
    rintro rfl
    exact hcB (h6.unique ⟨hj.at_left, hc⟩).symm
  exact h.ill_drop h1.1.joins_far h1.2 (btw_of_at ha h3.1) h2.1.joins_far h2.2
    (btw_of_at hb h4.1) hin hj hu1 hu4 hu3 hu2 huz ((vis_iff hj).1 hv) hin'
    (fun a'' b'' ha'' hb'' => by rwa [ha''.unique h7, hb''.unique h8])

end IsTrainTrack

end Rep

end MetaMathlibExt.FreeSplitting.Internal
