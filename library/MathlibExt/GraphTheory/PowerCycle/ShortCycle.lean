/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Balls

/-!
# A short cycle with two choices of length

In the absence of a short cycle there are two forward choices at every step and
no collisions, giving too many vertices. The two halves of a shortest cycle are
geodesic, so they meet each ball in few vertices. Moving one endpoint of a half
one step back gives the desired pair of lengths.
-/

@[expose] public section

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {X C : Finset V} {x y : V} {g r i : ℕ}

/-- Every radius-`i` ball in `X` meets `C` in at most `k(i+1)` vertices. -/
def Thin (G : SimpleGraph V) (X C : Finset V) (k : ℕ) : Prop :=
  ∀ z i, ∃ F : Finset V, F.card ≤ k * (i + 1) ∧ ∀ u ∈ C, Reach G X z u i → u ∈ F

/-- A pair of exact lengths differing by two between distinct vertices in `C`,
with both interiors contained in `C` away from these vertices. -/
structure Switch (G : SimpleGraph V) (C : Finset V) (x y : V) (k : ℕ) : Prop where
  left : x ∈ C
  right : y ∈ C
  ne : x ≠ y
  pos : 0 < k
  short : ∃ S ⊆ C, x ∉ S ∧ y ∉ S ∧ Piece G S x y k
  long : ∃ S ⊆ C, x ∉ S ∧ y ∉ S ∧ Piece G S x y (k + 2)

/-- A switch can be traversed in either direction. -/
theorem Switch.symm {k : ℕ} (h : Switch G C x y k) : Switch G C y x k := by
  obtain ⟨S, hs, hx, hy, p⟩ := h.short
  obtain ⟨T, ht, hx', hy', q⟩ := h.long
  exact ⟨h.right, h.left, h.ne.symm, h.pos, ⟨S, hs, hy, hx, p.symm⟩, ⟨T, ht, hy', hx', q.symm⟩⟩

private def GirthAtLeast (G : SimpleGraph V) (X : Finset V) (g : ℕ) : Prop :=
  ∀ (x : V) (w : G.Walk x x), w.IsCycle → (∀ z ∈ w.support, z ∈ X) → g ≤ w.length

private theorem unique (h : GirthAtLeast G X g) {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (sp : ∀ z ∈ p.support, z ∈ X) (sq : ∀ z ∈ q.support, z ∈ X)
    (hl : p.length + q.length < g) : p = q := by
  by_contra ne
  obtain ⟨z, -, -, c, hc, hsub⟩ := hp.exists_isCycle_sublist_of_ne hq ne
  have hb := h z c hc fun u hu => ((List.mem_append.mp (hsub.subset hu))).elim (sp u)
    (fun g => sq _ (List.mem_reverse.mp (List.mem_of_mem_tail g)))
  have hh := hsub.length_le
  simp only [Walk.length_support, List.length_append, List.length_tail, List.length_reverse] at hh
  omega

private theorem branching (h : GirthAtLeast G X (2 * r + 1)) (hx : x ∈ X)
    (hd : ∀ v ∈ X, 3 ≤ (nbr G X v).card) (hi : i ≤ r) :
    ∃ S ⊆ X, 2 ^ i ≤ S.card ∧ ∀ z ∈ S, ∃ p : G.Walk z x, p.IsPath ∧ p.length = i ∧
      ∀ v ∈ p.support, v ∈ X := by
  classical
  induction i with
  | zero =>
    refine ⟨{x}, singleton_subset_iff.mpr hx, by simp, ?_⟩
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨.nil, Walk.IsPath.mk' (by simp), rfl, by simpa using hx⟩
  | succ i ih =>
    obtain ⟨S, hs, hb, hw⟩ := ih (by omega)
    choose p path len stay using fun z : S => hw z.val z.property
    let T (z : S) := (nbr G X z.val).erase ((p z).getVert 1)
    have card (z : S) : 2 ≤ (T z).card := by
      have hdeg := hd _ (hs z.property)
      unfold T
      by_cases he : (p z).getVert 1 ∈ nbr G X z.val
      · rw [card_erase_of_mem he]; omega
      · rw [erase_eq_of_notMem he]; omega
    have extend (z : S) (v : V) (hv : v ∈ T z) : ∃ q : G.Walk v x,
        q.IsPath ∧ q.length = i + 1 ∧ (∀ u ∈ q.support, u ∈ X) ∧ q.getVert 1 = z.val := by
      obtain ⟨hne, he⟩ := mem_erase.mp hv
      obtain ⟨hvX, adj⟩ := mem_nbr.mp he
      have notin : v ∉ (p z).support := by
        intro hv'
        let q := (p z).takeUntil v hv'
        have hq : q.length ≤ i := by
          have := List.idxOf_lt_length_of_mem hv'
          rw [Walk.length_support, len] at this
          rw [show q.length = _ from (p z).length_takeUntil hv']; omega
        have eq : q = Walk.cons adj .nil := by
          apply unique h ((path z).takeUntil hv')
          · exact Walk.IsPath.mk' (by simp [adj.ne])
          · exact fun u hu => stay z u ((p z).support_takeUntil_subset_support hv' hu)
          · simp [hvX, hs z.property]
          · change q.length + (Walk.cons adj .nil).length < _
            simp only [Walk.length_cons, Walk.length_nil]; omega
        have e : (p z).support.idxOf v = 1 := by
          rw [← (p z).length_takeUntil hv']
          exact (congrArg Walk.length eq).trans rfl
        exact hne (by rw [← e, (p z).getVert_support_idxOf hv'])
      refine ⟨Walk.cons adj.symm (p z), (path z).cons notin, by simp [len], ?_, ?_⟩
      · simpa [hvX] using stay z
      · rw [Walk.getVert_cons _ _ (by decide), Nat.sub_self, Walk.getVert_zero]
    have dis : (↑(univ : Finset S) : Set S).PairwiseDisjoint T := by
      intro z _ w _ ne
      apply Finset.disjoint_left.mpr
      intro v hz hw
      obtain ⟨a, ha, la, sa, ea⟩ := extend z v hz
      obtain ⟨b, hb, lb, sb, eb⟩ := extend w v hw
      have eq := unique h ha hb sa sb (by omega)
      exact ne (Subtype.ext (ea.symm.trans
        ((congrArg (fun q : G.Walk v x => q.getVert 1) eq).trans eb)))
    refine ⟨univ.biUnion T, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨z, -, hz⟩ := mem_biUnion.mp hv
      exact (mem_nbr.mp (mem_erase.mp hz).2).1
    · rw [card_biUnion dis, pow_succ]
      refine le_trans ?_ (sum_le_sum (s := univ) (fun z _ => card z))
      simpa using Nat.mul_le_mul_right 2 hb
    · intro v hv
      obtain ⟨z, -, hz⟩ := mem_biUnion.mp hv
      obtain ⟨a, ha, la, sa, -⟩ := extend z v hz
      exact ⟨a, ha, la, sa⟩

private theorem shortest (hx : X.Nonempty) (hd : ∀ v ∈ X, 3 ≤ (nbr G X v).card)
    (hn : X.card < 2 ^ r) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ (∀ z ∈ p.support, z ∈ X) ∧
      p.length ≤ 2 * r ∧ GirthAtLeast G X p.length := by
  classical
  let P (k : ℕ) := ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ (∀ z ∈ p.support, z ∈ X) ∧
    p.length = k
  have some : ∃ k ≤ 2 * r, P k := by
    by_contra! bad
    have h : GirthAtLeast G X (2 * r + 1) := by
      intro x p hp hs
      exact Nat.lt_of_not_ge (fun g => bad _ g ⟨x, p, hp, hs, rfl⟩)
    obtain ⟨x, hx⟩ := hx
    obtain ⟨S, sub, ge, -⟩ := branching h hx hd le_rfl
    exact hn.not_ge (ge.trans (card_le_card sub))
  obtain ⟨k, hk, hpk⟩ := some
  have ex : ∃ k, P k := ⟨k, hpk⟩
  obtain ⟨x, p, hp, hs, he⟩ := Nat.find_spec ex
  refine ⟨x, p, hp, hs, he.le.trans ((Nat.find_min' ex hpk).trans hk), ?_⟩
  exact fun z q hq hq' => he.le.trans (Nat.find_min' ex ⟨z, q, hq, hq', rfl⟩)

private theorem geodesic (h : GirthAtLeast G X g) {p : G.Walk x y}
    (hp : p.IsPath) (hs : ∀ z ∈ p.support, z ∈ X) (hl : 2 * p.length ≤ g)
    (hw : Reach G X x y i) : p.length ≤ i := by
  classical
  obtain ⟨w, hw, sw⟩ := hw
  have le := w.length_bypass_le_length.trans hw
  by_contra! bad
  have eq := unique h hp w.bypass_isPath hs (fun _ g => sw _ (w.support_bypass_subset_support g))
    (by omega)
  exact bad.not_ge (eq ▸ le)

variable [DecidableEq V]

/-- The support of a shortest walk inside `X` meets each radius-`i` ball in `X` in
at most `2(i+1)` vertices. -/
theorem thin_path (p : G.Walk x y) (hs : ∀ z ∈ p.support, z ∈ X)
    (hg : ∀ i, Reach G X x y i → p.length ≤ i) : Thin G X p.support.toFinset 2 := by
  classical
  intro z i
  let S := (range (p.length + 1)).filter fun n => Reach G X z (p.getVert n) i
  refine ⟨S.image p.getVert, card_image_le.trans ?_, ?_⟩
  · by_cases h : S.Nonempty
    · let m := S.min' h
      have hm := mem_filter.mp (min'_mem S h)
      have pre : Reach G X x (p.getVert m) m := by
        refine ⟨p.take m, by rw [Walk.take_length]; omega, ?_⟩
        intro u hu
        rw [Walk.support_take] at hu
        exact hs _ (List.mem_of_mem_take hu)
      have sub : S ⊆ Icc m (m + 2 * i) := by
        intro j hj
        obtain ⟨hle, hr⟩ := mem_filter.mp hj
        have hle' := mem_range.mp hle
        have post : Reach G X (p.getVert j) y (p.length - j) := by
          refine ⟨p.drop j, by rw [Walk.drop_length], ?_⟩
          intro u hu
          rw [Walk.drop_support_eq_support_drop_min] at hu
          exact hs _ (List.mem_of_mem_drop hu)
        have hm' : Reach G X z (p.getVert m) i := hm.2
        have := hg _ (((pre.trans hm'.symm).trans hr).trans post)
        exact mem_Icc.mpr ⟨min'_le _ _ hj, by omega⟩
      have := card_le_card sub
      rw [Nat.card_Icc] at this
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  · intro u hu hr
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hu)
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩, rfl⟩

private theorem cycle_thin {p : G.Walk x x} (hp : p.IsCycle) (hs : ∀ z ∈ p.support, z ∈ X)
    (hg : GirthAtLeast G X p.length) (he : p.length = r + r) :
    Thin G X p.support.toFinset 4 := by
  have hl := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have sp (z) (hz : z ∈ (p.take r).support) : z ∈ X := by
    rw [Walk.support_take] at hz
    exact hs z (List.mem_of_mem_take hz)
  have sq (z) (hz : z ∈ (p.drop r).support) : z ∈ X := by
    rw [Walk.drop_support_eq_support_drop_min] at hz
    exact hs z (List.mem_of_mem_drop hz)
  intro z i
  obtain ⟨A, ha, hA⟩ := thin_path (p.take r) sp
    (fun _ => geodesic hg (hp.isPath_take (by omega)) sp (by rw [Walk.take_length]; omega)) z i
  obtain ⟨B, hb, hB⟩ := thin_path (p.drop r) sq
    (fun _ => geodesic hg (hp.isPath_drop (by omega)) sq (by rw [Walk.drop_length]; omega)) z i
  refine ⟨A ∪ B, (card_union_le _ _).trans (by omega), ?_⟩
  intro u hu h
  have h' := List.mem_toFinset.mp hu
  rw [← p.append_take_drop_eq r, Walk.mem_support_append_iff] at h'
  exact mem_union.mpr (h'.imp (fun g => hA _ (List.mem_toFinset.mpr g) h)
    (fun g => hB _ (List.mem_toFinset.mpr g) h))

private theorem cycle_switch {p : G.Walk x x} (hp : p.IsCycle) (he : p.length = r + r) :
    Switch G p.support.toFinset x (p.getVert (r - 1)) (r - 1) := by
  have hl := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  let i := r - 1
  have hi : i < p.length := by unfold i; omega
  have hi' : 0 < i := by unfold i; omega
  have ne : x ≠ p.getVert i := by
    intro h
    have hpath := hp.isPath_take hi
    have heq : (p.take i).getVert i = x := by rw [Walk.take_getVert, min_self]; exact h.symm
    have := (hpath.getVert_eq_start_iff (by rw [Walk.take_length]; omega)).mp heq
    omega
  let S := p.support.toFinset \ {x, p.getVert i}
  have hx : x ∉ S := by simp [S]
  have hy : p.getVert i ∉ S := by simp [S]
  refine ⟨List.mem_toFinset.mpr p.start_mem_support,
    List.mem_toFinset.mpr (p.getVert_mem_support i),
    ne, hi', ⟨S, sdiff_subset, hx, hy, ?_⟩, ⟨S, sdiff_subset, hx, hy, ?_⟩⟩
  · have e : (p.take i).length = r - 1 := by rw [Walk.take_length, min_eq_left hi.le]
    conv => arg 5; rw [← e]
    apply piece_of_path _ (hp.isPath_take hi) (Walk.not_nil_of_ne ne)
    intro z hz nx ny
    rw [Walk.support_take] at hz
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_take hz), by simp [nx, ny]⟩
  · have e : (p.drop i).length = r - 1 + 2 := by rw [Walk.drop_length]; unfold i; omega
    rw [← e]
    apply Piece.symm
    apply piece_of_path _ (hp.isPath_drop hi') (Walk.not_nil_of_ne ne.symm)
    intro z hz ny nx
    rw [Walk.drop_support_eq_support_drop_min] at hz
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_drop hz), by simp [nx, ny]⟩

omit [DecidableEq V] in
/-- In a graph with a proper Boolean coloring, a nonempty set `X` of size less than `2^r`
with minimum internal degree three contains a switch of shorter length at most `2r`.
Its reservation has at most `2r + 1` vertices and is thin in `X` with constant four. -/
theorem short_switch (hx : X.Nonempty) (hd : ∀ v ∈ X, 3 ≤ (nbr G X v).card)
    (hn : X.card < 2 ^ r) (d : V → Bool) (hc : ∀ u v, G.Adj u v → d u ≠ d v) :
    ∃ C ⊆ X, C.card ≤ 2 * r + 1 ∧ Thin G X C 4 ∧
      ∃ x y k, k ≤ 2 * r ∧ Switch G C x y k := by
  classical
  obtain ⟨x, p, hp, hs, hl, hg⟩ := shortest hx hd hn
  obtain ⟨l, el, hr, e⟩ := interior p hp.not_nil
  have hnd := hp.support_nodup
  rw [el, List.tail_cons] at hnd
  have h : Circuit G p.length := ⟨x, l, hr,
    (List.nodup_append_comm (l₁ := l) (l₂ := [x])).mp hnd, e.symm⟩
  obtain ⟨b, hb⟩ := h.even d hc
  refine ⟨p.support.toFinset, fun _ g => hs _ (List.mem_toFinset.mp g),
    p.support.toFinset_card_le.trans ?_, cycle_thin hp hs hg hb, x, _, _, ?_, cycle_switch hp hb⟩
  · rw [Walk.length_support]; omega
  · omega

end MathlibExt.GraphTheory.PowerCycle
