/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Gates

/-!
# Legal paths of a representative of least stretch

A path is legal when no iterate of the derivative identifies the two edges of the path at any of its
inner vertices. Suppose that a representative with finitely many orbits of edges stretches every
edge at most by the least possible factor `c > 1` (`Minimal`), for positive lengths. Then it maps
every edge to a legal path.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] (T : Tree G V J)

/-- The vertex `u` lies on the path from `x` to `y`. -/
@[expose] public def Btw (x u y : V) : Prop := T.sep x u ⊆ T.sep x y

variable {T}

-- The edges of the last part of a path are those not on the first part.
public theorem Btw.sep_right {x u y : V} (h : T.Btw x u y) :
    T.sep u y = T.sep x y \ T.sep x u := T.sep_of_subset h

-- The vertices of a path do not depend on its orientation.
public theorem Btw.symm {x u y : V} (h : T.Btw x u y) : T.Btw y u x := by
  unfold Btw
  rw [T.sep_comm y u, T.sep_comm y x, h.sep_right]
  exact Set.sdiff_subset

-- The edges of a path are those of its two parts at a vertex.
public theorem Btw.sep_eq {x u y : V} (h : T.Btw x u y) : T.sep x y = T.sep x u ∪ T.sep u y := by
  rw [h.sep_right, Set.union_sdiff_cancel h]

-- The two parts of a path at a vertex have no common edge.
public theorem Btw.disjoint {x u y : V} (h : T.Btw x u y) : Disjoint (T.sep x u) (T.sep u y) := by
  rw [h.sep_right]; exact Set.disjoint_sdiff_right

-- If two paths that meet at a vertex have no common edge, the vertex lies between their ends.
public theorem btw_of_disjoint {x u y : V} (h : Disjoint (T.sep x u) (T.sep u y)) :
    T.Btw x u y := by
  intro e he
  have h1 : e ∉ T.sep u y := Set.disjoint_left.1 h he
  rw [mem_sep, not_not] at h1
  rw [mem_sep] at he ⊢
  rwa [← h1]

-- Two paths from a vertex that start with different edges have no edge in common.
private theorem disjoint_of_first_ne {v x y : V} {b : G × J} (hbv : T.At b v)
    (hb : b ∈ T.sep v y) (h : ∀ a, T.At a v → a ∈ T.sep v x → a ≠ b) :
    Disjoint (T.sep v x) (T.sep v y) := by
  -- induction along the path from `x` to `v`
  have key : ∀ n : ℕ, ∀ x, (T.sep_finite v x).toFinset.card = n →
      (∀ a, T.At a v → a ∈ T.sep v x → a ≠ b) → Disjoint (T.sep v x) (T.sep v y) := by
    classical
    intro n
    induction n with
    | zero =>
      intro x hn _
      rw [Finset.card_eq_zero] at hn
      have : T.sep v x = ∅ := by simpa using hn
      rw [this]; exact Set.empty_disjoint _
    | succ n ih =>
      intro x hn hx
      have hxv : x ≠ v := by
        rintro rfl; simp [sep_self] at hn
      obtain ⟨d, hdx, hd⟩ := T.exists_first hxv
      obtain ⟨x', hx'⟩ := hdx.exists_joins
      have hsep : T.sep v x' = T.sep v x \ {d} := by
        rw [T.sep_comm v x', hx'.sep_eq hd, T.sep_comm v x]
      have hdvx : d ∈ T.sep v x := by rw [T.sep_comm]; exact hd
      have hsub : T.sep v x' ⊆ T.sep v x := by rw [hsep]; exact Set.sdiff_subset
      have hcard : (T.sep_finite v x').toFinset.card = n := by
        have h2 : (T.sep_finite v x').toFinset = (T.sep_finite v x).toFinset.erase d := by
          ext e; simp [hsep, and_comm]
        rw [h2, Finset.card_erase_of_mem (by simpa using hdvx), hn, Nat.add_sub_cancel]
      have hIH := ih x' hcard fun a ha ha' => hx a ha (hsub ha')
      have hdy : d ∉ T.sep v y := by
        intro hdy
        by_cases hvx' : x' = v
        · subst hvx'
          exact hx d hx'.symm.at_left hdvx (T.first_unique hx'.symm.at_left hbv hdy hb)
        · obtain ⟨g, hg, hg'⟩ := T.exists_first hvx'
          have hdx'v : d ∉ T.sep v x' := by rw [hsep]; exact fun h => h.2 rfl
          have h3 : d ∈ T.sep x' y := by
            rw [mem_sep, not_not] at hdx'v
            rw [mem_sep] at hdy ⊢
            rwa [← hdx'v]
          have hgd : g ≠ d := by
            rintro rfl
            rw [T.sep_comm] at hg'
            exact hdx'v hg'
          have h4 : g ∉ T.sep x' y := fun h4 =>
            hgd (T.first_unique hg hx'.symm.at_left h4 h3)
          have h5 : g ∈ T.sep v y := by
            rw [mem_sep, not_not] at h4
            rw [mem_sep] at hg' ⊢
            rw [← h4]; exact Ne.symm hg'
          exact Set.disjoint_left.1 hIH (by rw [T.sep_comm]; exact hg') h5
      rw [Set.disjoint_left]
      intro e he hey
      by_cases hed : e = d
      · exact hdy (hed ▸ hey)
      · exact Set.disjoint_left.1 hIH (by rw [hsep]; exact ⟨he, hed⟩) hey
  exact key _ x rfl h

-- A vertex whose first edges towards `x` and `y` differ lies between them.
public theorem btw_of_first_ne {v x y : V} {a b : G × J} (hav : T.At a v) (hbv : T.At b v)
    (ha : a ∈ T.sep v x) (hb : b ∈ T.sep v y) (hab : a ≠ b) : T.Btw x v y := by
  refine btw_of_disjoint ?_
  rw [T.sep_comm x v]
  exact disjoint_of_first_ne hbv hb fun a' ha' ha'' => by
    rw [T.first_unique ha' hav ha'' ha]; exact hab

-- A vertex on the first part of a path is on the path.
public theorem Btw.trans_left {x u v y : V} (h : T.Btw x v y) (h' : T.Btw x u v) :
    T.Btw x u y := h'.trans h

end Tree

namespace Rep

variable {α : G ≃* G} {J : Type} (r : Rep α J)

/-- No iterate of the derivative identifies the edges `a` and `b` at the vertex `u`. -/
@[expose] public def LegalTurn (u : r.V) (a b : G × J) : Prop := ∀ k, ¬ r.Merge k u {a, b}

/-- The path from `x` to `y` takes only legal turns. -/
@[expose] public def LegalPath (x y : r.V) : Prop :=
  ∀ u a b, r.T.Btw x u y → r.T.At a u → r.T.At b u → a ∈ r.T.sep u x → b ∈ r.T.sep u y →
    r.LegalTurn u a b

variable {r}

-- The two edges of a legal turn are different.
public theorem LegalTurn.ne {u : r.V} {a b : G × J} (h : r.LegalTurn u a b) : a ≠ b := by
  rintro rfl
  exact h 0 (by simp [Merge])

-- Legality of a turn does not depend on the order of its edges.
public theorem LegalTurn.symm {u : r.V} {a b : G × J} (h : r.LegalTurn u a b) :
    r.LegalTurn u b a := by
  intro k; rw [Set.pair_comm]; exact h k

-- The derivative of a legal turn is legal.
public theorem LegalTurn.der {u : r.V} {a b a' b' : G × J} (h : r.LegalTurn u a b)
    (ha : r.Der u a a') (hb : r.Der u b b') : r.LegalTurn (r.f u) a' b' := by
  intro k hk
  refine h (k + 1) ⟨{a', b'}, ?_, hk, ?_⟩
  · rintro e (rfl | rfl)
    · exact ha.choose_spec.2.1
    · exact hb.choose_spec.2.1
  · rintro e (rfl | rfl)
    · exact ⟨a', by simp, ha⟩
    · exact ⟨b', by simp, hb⟩

-- Legality of a path does not depend on its orientation.
public theorem LegalPath.symm {x y : r.V} (h : r.LegalPath x y) : r.LegalPath y x :=
  fun u a b hu ha hb ha' hb' => (h u b a hu.symm hb ha hb' ha').symm

-- A part of a legal path is legal.
public theorem LegalPath.sub_right {x u y : r.V} (h : r.LegalPath x y) (hu : r.T.Btw x u y) :
    r.LegalPath u y := by
  intro v a b hv ha hb ha' hb'
  have h1 : r.T.sep u v ⊆ r.T.sep x y := hv.trans (by rw [hu.sep_right]; exact Set.sdiff_subset)
  have hd := hu.disjoint
  have h2 : r.T.Btw x u v := Tree.btw_of_disjoint (hd.mono_right hv)
  have h3 : r.T.Btw x v y := by
    unfold Tree.Btw
    rw [h2.sep_eq]; exact Set.union_subset hu h1
  refine h v a b h3 ha hb ?_ hb'
  have h4 : r.T.sep v u ⊆ r.T.sep v x := h2.symm
  exact h4 ha'

-- The first part of a legal path is legal.
public theorem LegalPath.sub_left {x u y : r.V} (h : r.LegalPath x y) (hu : r.T.Btw x u y) :
    r.LegalPath x u := (h.symm.sub_right hu.symm).symm

-- The path from a vertex to itself is legal.
public theorem legalPath_self (x : r.V) : r.LegalPath x x := by
  intro u a b hu ha hb ha' hb'
  unfold Tree.Btw at hu
  rw [r.T.sep_self, Set.subset_empty_iff] at hu
  rw [r.T.eq_of_sep_eq_empty hu, r.T.sep_self] at ha'
  exact ha'.elim

-- Joining two legal paths at a legal turn gives a legal path.
public theorem LegalPath.append {x u y : r.V} (h1 : r.LegalPath x u) (h2 : r.LegalPath u y)
    (h : ∀ a b, r.T.At a u → r.T.At b u → a ∈ r.T.sep u x → b ∈ r.T.sep u y →
      r.LegalTurn u a b) : r.T.Btw x u y ∧ r.LegalPath x y := by
  have hu : r.T.Btw x u y := by
    by_cases hx : x = u
    · subst hx; intro e he; rw [r.T.sep_self] at he; exact he.elim
    by_cases hy : y = u
    · subst hy; exact subset_rfl
    obtain ⟨a, ha, ha'⟩ := r.T.exists_first (Ne.symm hx)
    obtain ⟨b, hb, hb'⟩ := r.T.exists_first (Ne.symm hy)
    exact Tree.btw_of_first_ne ha hb ha' hb' (h a b ha hb ha' hb').ne
  refine ⟨hu, fun v a b hv ha hb ha' hb' => ?_⟩
  by_cases hvu : v = u
  · subst hvu; exact h a b ha hb ha' hb'
  -- the first edge from `v` towards `u` leads to `x` or to `y`
  obtain ⟨d, hd, hd'⟩ := r.T.exists_first hvu
  have hd2 : d ∈ r.T.sep v x ∨ d ∈ r.T.sep v y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h3, h4⟩ := hcon
    rw [Tree.mem_sep, not_not] at h3 h4
    rw [Tree.mem_sep, h3] at hd'
    have h5 : d ∈ r.T.sep x u := hd'
    have h6 := hu h5
    rw [Tree.mem_sep] at h6
    exact h6 (h3.symm.trans h4)
  rcases hd2 with h3 | h3
  · -- `v` lies between `u` and `y`
    have h4 := r.T.first_unique hd ha h3 ha'
    subst h4
    have hdb : d ≠ b := by
      rintro rfl
      have := hv.disjoint
      rw [r.T.sep_comm x v] at this
      exact Set.disjoint_left.1 this ha' hb'
    exact h2 v d b (Tree.btw_of_first_ne hd hb hd' hb' hdb) hd hb hd' hb'
  · have h4 := r.T.first_unique hd hb h3 hb'
    subst h4
    have hda : a ≠ d := by
      rintro rfl
      have := hv.disjoint
      rw [r.T.sep_comm x v] at this
      exact Set.disjoint_left.1 this ha' hb'
    exact h1 v a d (Tree.btw_of_first_ne ha hd ha' hd' hda) ha hd ha' hd'

section Minimal

variable {c : ℝ} [Finite J] {l : J → ℝ}

-- Let `Minimal α c` hold with `c > 1`. If a representative with finitely many orbits of edges
-- stretches every edge at most by the factor `c`, for positive lengths, then it maps edges to legal
-- paths.
public theorem legalPath_image (hmin : Minimal α c) (hc : 1 < c) (hl : ∀ j, 0 < l j)
    (h : r.Lip l c) {e : G × J} {x y : r.V} (hxy : r.T.Joins e x y) :
    r.LegalPath (r.f x) (r.f y) := by
  intro u a b hu ha hb ha' hb' k hk
  have hc0 : 0 < c := one_pos.trans hc
  have hux : u ≠ r.f x := by rintro rfl; rw [r.T.sep_self] at ha'; exact ha'
  have huy : u ≠ r.f y := by rintro rfl; rw [r.T.sep_self] at hb'; exact hb'
  -- subdivide the edge at the point that goes to `u`
  have hF := fits_singleton hxy hu huy hux
  let r' := r.ins hF.star hF.nonempty hF.other u
  obtain ⟨R, hi, hρ⟩ : ∃ R : r.Refines r', (∀ x, R.i x = Sum.inl x) ∧ R.ρ = insMap r x {e} :=
    hF.exists_refines
  let p : r'.V := (Sum.inr 1 : r.V ⊕ G)
  have hp : ∀ g : G, g • p = p → g = 1 := by
    intro g hg
    have h5 : (Sum.inr (g * 1) : r.V ⊕ G) = Sum.inr 1 := hg
    simpa using h5
  have hj := joins_new hF
  -- the two edges at the new vertex
  have hstar : ∀ e', r'.T.At e' p → e' = (1, none) ∨ e' = (e.1, some e.2) := by
    rintro ⟨g, _ | j⟩ he'
    · left
      rcases he' with h1 | h1
      · have h2 : (Sum.inl (g • x) : r.V ⊕ G) = Sum.inr 1 := h1
        exact absurd h2 Sum.inl_ne_inr
      · have h2 : (Sum.inr (g * 1) : r.V ⊕ G) = Sum.inr 1 := h1
        have h3 : g = 1 := by simpa using h2
        rw [h3]
    · right
      have key : ∀ z : r.V, g • Tree.newEnd x {e} z j = (Sum.inr 1 : r.V ⊕ G) → (g, j) = e := by
        intro z hz
        by_cases h' : ∃ g, (g, j) ∈ ({e} : Set (G × J)) ∧ g • z = x
        · unfold Tree.newEnd at hz
          rw [dite_eq_left h'] at hz
          have h3 : g * h'.choose⁻¹ = 1 := Sum.inr_injective hz
          have h4 := h'.choose_spec.1
          rw [mul_inv_eq_one] at h3
          rw [h3]; exact h4
        · push Not at h'
          rw [Tree.newEnd_eq_inl h'] at hz
          simp at hz
      rcases he' with h1 | h1
      · rw [← key _ h1]
      · rw [← key _ h1]
  -- the derivatives of the two edges
  obtain ⟨a₁, ha₁⟩ := R.ex a u ha
  obtain ⟨b₁, hb₁⟩ := R.ex b u hb
  have hfp : r'.f p = R.i u := by
    rw [hi]
    change (Sum.inl (α 1 • u) : r.V ⊕ G) = Sum.inl u
    rw [map_one, one_smul]
  have hsepR : ∀ {d : G × J} {d' : G × Option J} {z : r.V}, R.ρ u d d' → d ∈ r.T.sep u z →
      d' ∈ r'.T.sep (R.i u) (R.i z) := by
    intro d d' z hd hz
    rw [hi, hi]
    rw [hρ] at hd
    exact insMap_sep hF.star hd hz
  have hd1 : r'.Der p (1, none) a₁ := by
    refine ⟨R.i x, ?_, ?_, ?_⟩
    · rw [hi]; exact hj.symm
    · rw [hfp]; exact (R.at_ _ _ _ ha₁).2
    · rw [hfp, R.f_i]; exact hsepR ha₁ ha'
  have hd2 : r'.Der p (e.1, some e.2) b₁ := by
    have hjoin : r'.T.Joins (e.1, some e.2) p (R.i y) := by
      rw [hi]
      -- the other end of the edge was not moved
      have hoth : ∀ z z' : r.V, e.1 • z = x → e.1 • z' = y →
          e.1 • Tree.newEnd x {e} z' e.2 = (Sum.inl y : r.V ⊕ G) := by
        intro z z' _ hz'
        rw [Tree.newEnd_eq_inl, Sum.smul_inl, hz']
        intro g hg hgz
        have h3 : g = e.1 := congrArg Prod.fst (Set.mem_singleton_iff.1 hg)
        rw [h3, hz'] at hgz
        exact hxy.ne hgz.symm
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨?_, hoth _ _ h1 h2⟩
        change e.1 • Tree.newEnd x {e} (r.T.o e.2) e.2 = (Sum.inr 1 : r.V ⊕ G)
        rw [Tree.newEnd_o hF.star (g := e.1) rfl h1]
        simp
      · right
        refine ⟨?_, hoth _ _ h1 h2⟩
        change e.1 • Tree.newEnd x {e} (r.T.t e.2) e.2 = (Sum.inr 1 : r.V ⊕ G)
        rw [Tree.newEnd_t hF.star (g := e.1) rfl h1]
        simp
    refine ⟨R.i y, hjoin, ?_, ?_⟩
    · rw [hfp]; exact (R.at_ _ _ _ hb₁).2
    · rw [hfp, R.f_i]; exact hsepR hb₁ hb'
  -- transport the identification of the two edges
  have hM : r'.Merge k (r'.f p) {a₁, b₁} := by
    rw [hfp]
    refine (R.merge hk).mono ?_
    rintro d (rfl | rfl)
    · exact ⟨a, by simp, ha₁⟩
    · exact ⟨b, by simp, hb₁⟩
  refine not_merge hmin hc k r' (hF.pos hl hc0 h fun j => f_ne hmin r hl hc0 h (e := (1, j))
    (Or.inl ⟨by simp [Tree.src], by simp [Tree.tgt]⟩)) (hF.lip (fun j => (hl j).le) hc0 h) p hp
    ⟨_, hj.symm.at_left⟩ ⟨{a₁, b₁}, ?_, hM, ?_⟩
  · rintro d (rfl | rfl)
    · exact hd1.choose_spec.2.1
    · exact hd2.choose_spec.2.1
  · intro d hd
    rcases hstar d hd with rfl | rfl
    · exact ⟨a₁, by simp, hd1⟩
    · exact ⟨b₁, by simp, hd2⟩

end Minimal

end Rep

end MetaMathlibExt.FreeSplitting.Internal
