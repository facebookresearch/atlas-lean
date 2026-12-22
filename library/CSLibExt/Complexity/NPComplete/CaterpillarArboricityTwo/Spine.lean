/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs

/-!
# Local certificates for caterpillar forests

Number each component's spine from one end, starting at one. Give its other vertices
rank zero. Direct edges from lower to higher rank. Checking that there is at most one
outgoing edge and at most one incoming edge from a positive rank suffices: a cycle
would have a minimum with two outgoing edges, and following increasing ranks from a
minimum positive rank traces a spine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {r : V → ℕ}

/-- Adjacent vertices have different ranks. Each vertex has at most one higher neighbour
and at most one lower neighbour of positive rank. -/
structure SpineRanks (G : SimpleGraph V) (r : V → ℕ) : Prop where
  ne : ∀ ⦃x y⦄, G.Adj x y → r x ≠ r y
  up : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → r x < r y → r x < r z → y = z
  down : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → 0 < r y → 0 < r z → r y < r x → r z < r x →
    y = z

private theorem acyclic (h : SpineRanks G r) : G.IsAcyclic := by
  classical
  intro a p hp
  obtain ⟨x, hx, hmin⟩ := p.support.toFinset.exists_min_image r
    ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  have hx' := List.mem_toFinset.mp hx
  let q := p.rotate x hx'
  have hc : q.IsCycle := hp.rotate hx'
  have hlt (i : ℕ) (he : G.Adj x (q.getVert i)) : r x < r (q.getVert i) :=
    lt_of_le_of_ne (hmin _ (List.mem_toFinset.mpr
      ((p.mem_support_rotate_iff x hx').mp (q.getVert_mem_support i)))) (h.ne he)
  have hs := q.adj_snd hc.not_nil
  have ht := (q.adj_penultimate hc.not_nil).symm
  exact hc.snd_ne_penultimate (h.up hs ht (hlt 1 hs) (hlt (q.length - 1) ht))

/-- Follow higher neighbours. The only positive neighbour that could be missed is
one below the starting vertex. -/
private theorem ascend (h : SpineRanks G r) (m : ℕ) (hm : ∀ v, r v ≤ m)
    (a : V) (ha : 0 < r a) : ∃ (b : V) (p : G.Walk a b), p.IsPath ∧
      (∀ x ∈ p.support, r a ≤ r x) ∧ ∀ x ∈ p.support, ∀ y, G.Adj x y → 0 < r y →
        y ∈ p.support ∨ (x = a ∧ r y < r a) := by
  by_cases hex : ∃ u, G.Adj a u ∧ r a < r u
  · obtain ⟨u, hu, hlu⟩ := hex
    obtain ⟨b, p, hp, hmin, hclosed⟩ := ascend h m hm u (ha.trans hlu)
    have hnot : a ∉ p.support := fun ha' => hlu.not_ge (hmin _ ha')
    refine ⟨b, .cons hu p, hp.cons hnot, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hlu.le.trans (hmin _ hx)
    · intro x hx y he hy
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases (h.ne he).lt_or_gt with hlt | hgt
        · exact Or.inl (List.mem_cons_of_mem _ (h.up he hu hlt hlu ▸ p.start_mem_support))
        · exact Or.inr ⟨rfl, hgt⟩
      · rcases hclosed x hx y he hy with hy' | ⟨rfl, hlt⟩
        · exact Or.inl (List.mem_cons_of_mem _ hy')
        · exact Or.inl (List.mem_cons.mpr (.inl (h.down he hu.symm hy ha hlt hlu)))
  · refine ⟨a, .nil, by simp, by simp, ?_⟩
    intro x hx y he _
    obtain rfl : x = a := by simpa using hx
    exact Or.inr ⟨rfl, lt_of_not_ge fun hle => hex ⟨y, he, lt_of_le_of_ne hle (h.ne he)⟩⟩
termination_by m - r a
decreasing_by have := hm u; omega

/-- On a finite vertex type the local rank conditions imply the existence of a dominating
path in every component and exclude cycles. -/
theorem SpineRanks.isCaterpillarForest [Finite V] (h : SpineRanks G r) : IsCaterpillarForest G := by
  classical
  let := Fintype.ofFinite V
  refine ⟨acyclic h, fun c => ?_⟩
  let s := Finset.univ.filter fun x => x ∈ c.supp ∧ 0 < r x
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := s.exists_min_image r hs
    obtain ⟨hac, hap⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨b, p, hp, hr, hc⟩ := ascend h (Finset.univ.sup r)
      (fun v => Finset.le_sup (f := r) (Finset.mem_univ v)) a hap
    refine ⟨a, b, p, hp, fun v hv => ?_⟩
    have reach := (reachable_iff_reflTransGen a v).mp (ConnectedComponent.exact
      (((c.mem_supp_iff _).mp hac).trans ((c.mem_supp_iff _).mp hv).symm))
    suffices v ∈ p.support ∨ r v = 0 ∧ ∃ w ∈ p.support, G.Adj v w from this.imp_right And.right
    clear hv
    induction reach with
    | refl => exact .inl p.start_mem_support
    | @tail x y _ he ih =>
      rcases ih with hx | ⟨hx, w, hw, he'⟩
      · by_cases hy : r y = 0
        · exact .inr ⟨hy, x, hx, he.symm⟩
        have hpos := Nat.pos_of_ne_zero hy
        rcases hc x hx y he hpos with hmem | ⟨rfl, hlt⟩
        · exact .inl hmem
        · exact (hlt.not_ge (hmin y (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, c.mem_supp_of_adj_mem_supp hac he, hpos⟩))).elim
      · have heq := h.up he he' (lt_of_le_of_ne (by omega) (h.ne he))
          (lt_of_le_of_ne (by omega) (h.ne he'))
        exact .inl (heq.symm ▸ hw)
  · obtain ⟨a, ha⟩ := c.nonempty_supp
    have hz (x) (hx : x ∈ c.supp) : r x = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      hs ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hpos⟩⟩
    refine ⟨a, a, .nil, by simp, fun v hv => ?_⟩
    have heq : a = v := by
      obtain ⟨p⟩ := ConnectedComponent.exact
        (((c.mem_supp_iff _).mp ha).trans ((c.mem_supp_iff _).mp hv).symm)
      cases p with
      | nil => rfl
      | cons he _ => exact (h.ne he ((hz _ ha).trans
          (hz _ (c.mem_supp_of_adj_mem_supp ha he)).symm)).elim
    exact Or.inl (by simp [heq])

/-- A path to a dominated vertex can stay on the spine until its final step. -/
private theorem approach {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support ∨ ∃ w ∈ p.support, G.Adj x w) :
    ∃ q : G.Walk a x, q.IsPath ∧ ∀ y ∈ q.support, y ≠ x → y ∈ p.support := by
  classical
  rcases hx with hx | ⟨w, hw, he⟩
  · exact ⟨_, hp.takeUntil hx, fun _ hy _ => p.support_takeUntil_subset_support hx hy⟩
  by_cases hx : x ∈ p.support
  · exact ⟨_, hp.takeUntil hx, fun _ hy _ => p.support_takeUntil_subset_support hx hy⟩
  refine ⟨_, (hp.takeUntil hw).concat (fun h => hx (p.support_takeUntil_subset_support hw h))
    he.symm, fun y hy hne => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
  exact p.support_takeUntil_subset_support hw (hy.resolve_right hne)

/-- Numbering the vertices of each dominating path gives local ranks bounded by the
number of vertices, including in singleton components. -/
theorem IsCaterpillarForest.exists_spineRanks [Finite V] (h : IsCaterpillarForest G) :
    ∃ r : V → ℕ, SpineRanks G r ∧ ∀ x, r x ≤ Nat.card V := by
  classical
  choose a b p hp hc using h.2
  let rank (c : G.ConnectedComponent) (x : V) :=
    if hx : x ∈ (p c).support then ((p c).takeUntil x hx).length + 1 else 0
  let r (x : V) := rank (G.connectedComponentMk x) x
  have hr (c : G.ConnectedComponent) (x : V) (hx : x ∈ c.supp) : r x = rank c x := by
    unfold r
    rw [(c.mem_supp_iff _).mp hx]
  have pos (c : G.ConnectedComponent) (x : V) (hx : x ∈ c.supp) :
      0 < r x ↔ x ∈ (p c).support := by
    rw [hr c x hx]
    unfold rank
    split <;> simp_all only [Nat.zero_lt_succ, lt_self_iff_false, iff_self]
  have inj (c : G.ConnectedComponent) (x y : V) (hx : x ∈ c.supp) (hy : y ∈ c.supp)
      (hpx : 0 < r x) (hpy : 0 < r y) (heq : r x = r y) : x = y := by
    have mx := (pos c x hx).mp hpx
    have my := (pos c y hy).mp hpy
    simp only [hr c x hx, hr c y hy, rank, mx, my, dite_true, Nat.add_right_cancel_iff] at heq
    exact ((p c).getVert_length_takeUntil mx).symm.trans
      ((congrArg (p c).getVert heq).trans ((p c).getVert_length_takeUntil my))
  have step {x y : V} (he : G.Adj x y) (hx : 0 < r x) (hy : 0 < r y) :
      r x = r y + 1 ∨ r y = r x + 1 := by
    let c := G.connectedComponentMk x
    have cx : x ∈ c.supp := rfl
    have cy := c.mem_supp_of_adj_mem_supp cx he
    have mx := (pos c x cx).mp hx
    have my := (pos c y cy).mp hy
    have qx := (hp c).takeUntil mx
    have qy := (hp c).takeUntil my
    simp only [hr c x cx, hr c y cy, rank, mx, my, dite_true]
    by_cases hm : y ∈ ((p c).takeUntil x mx).support
    · left
      rw [h.1.path_concat qy qx he.symm hm, Walk.length_concat]
    · right
      have hm' := h.1.mem_support_of_ne_mem_support_of_adj_of_isPath qy qx he.symm hm
      rw [h.1.path_concat qx qy he hm', Walk.length_concat]
  have leaf (x : V) (hx : r x = 0) : ∃ w, ∀ y, G.Adj x y → 0 < r y ∧ y = w := by
    let c := G.connectedComponentMk x
    have cx : x ∈ c.supp := rfl
    obtain ⟨q, hq, hsub⟩ := approach (hp c) (hc c x cx)
    refine ⟨q.penultimate, fun y he => ?_⟩
    have cy := c.mem_supp_of_adj_mem_supp cx he
    obtain ⟨t, ht, hsub'⟩ := approach (hp c) (hc c y cy)
    have hnot : x ∉ t.support := fun hm =>
      (Nat.ne_of_gt ((pos c x cx).mpr (hsub' _ hm he.ne))) hx
    have hm := h.1.mem_support_of_ne_mem_support_of_adj_of_isPath hq ht he hnot
    exact ⟨(pos c y cy).mpr (hsub _ hm he.ne'), h.1.eq_penultimate_of_adj_end hq he hm⟩
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y he heq
    by_cases hx : r x = 0
    · have hy := ((leaf x hx).choose_spec y he).1
      omega
    have := step he (by omega) (by omega)
    omega
  · intro x y z hy hz hxy hxz
    by_cases hx : r x = 0
    · obtain ⟨w, hw⟩ := leaf x hx
      exact (hw _ hy).2.trans (hw _ hz).2.symm
    have := step hy (by omega) (by omega)
    have := step hz (by omega) (by omega)
    exact inj (G.connectedComponentMk x) y z (ConnectedComponent.sound hy.symm.reachable)
      (ConnectedComponent.sound hz.symm.reachable) (by omega) (by omega) (by omega)
  · intro x y z hy hz py pz hxy hxz
    have := step hy (by omega) py
    have := step hz (by omega) pz
    exact inj (G.connectedComponentMk x) y z (ConnectedComponent.sound hy.symm.reachable)
      (ConnectedComponent.sound hz.symm.reachable) py pz (by omega)
  · intro x
    unfold r rank
    split
    · next hx => exact ((hp _).takeUntil hx).length_lt_natCard
    · exact Nat.zero_le _

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
