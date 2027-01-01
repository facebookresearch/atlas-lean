/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.PerfectConnection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Representing triples by joining lattice regions

The terminal set is partitioned into connected regions. Each candidate junction links three
regions to a fourth region of lower rank. The necessary coverage conditions may count a region
twice by using the same test region for two labels.
-/

@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal

/-- Integer points of the plane. -/
abbrev Pt := ℤ × ℤ

variable {C H : Type} [DecidableEq C]

/-- A root, labels and junctions `holes`, with port, parent, rank and test maps. -/
structure Board (C H : Type) where
  root : C
  labels : Finset C
  holes : Finset H
  ports : H → Finset C
  parent : H → C
  rank : C → ℕ
  test : C → C

namespace Board

/-- Some set of junctions has each label of `b` as a port of exactly one member. -/
def Solved (b : Board C H) : Prop :=
  ∃ t : Finset H, t ⊆ b.holes ∧ ∀ c ∈ b.labels, ∃! h, h ∈ t ∧ c ∈ b.ports h

/-- The labels of `b` together with its root. -/
def all (b : Board C H) := insert b.root b.labels

/-- Some point of the region `f c` is a unit neighbour of `q`. -/
def Adjacent (f : C → Finset Pt) (c : C) (q : Pt) : Prop := ∃ p ∈ f c, UnitAdj p q

open Classical in
/-- The labels of `b` whose test region contains a unit neighbour of `q`. -/
noncomputable def touches (b : Board C H) (f : C → Finset Pt) (q : Pt) : Finset C :=
  b.labels.filter fun c => Adjacent f (b.test c) q

/-- The points of all regions of `b`, including the region of the root. -/
def Pts (b : Board C H) (f : C → Finset Pt) : Finset Pt := b.all.biUnion f

/-- The property `r` passes from each point of `s` to its unit neighbours in `s`. -/
def ClosedOn (s : Finset Pt) (r : Pt → Prop) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, UnitAdj p q → r p → r q

/-- Every property closed on `s` that holds at one point of `s` holds on all of `s`. -/
def Floods (s : Finset Pt) : Prop :=
  ∀ r, ClosedOn s r → ∀ p ∈ s, r p → ∀ q ∈ s, r q

/-- The consistency conditions on the root, tests, ports, parents and ranks of a board. -/
structure Correct (b : Board C H) : Prop where
  outside : b.root ∉ b.labels
  test_mem : ∀ c ∈ b.labels, b.test c ∈ b.labels
  three : ∀ h ∈ b.holes, (b.ports h).card = 3
  subset : ∀ h ∈ b.holes, b.ports h ⊆ b.labels
  parent_mem : ∀ h ∈ b.holes, b.parent h ∈ b.all
  lower : ∀ h ∈ b.holes, ∀ c ∈ b.ports h, b.rank (b.parent h) < b.rank c

/-- The conditions for regions `f` and junction points `pos` to draw `b` in the lattice. -/
structure Drawing (b : Board C H) (f : C → Finset Pt) (pos : H → Pt) : Prop where
  nonempty : ∀ c ∈ b.all, (f c).Nonempty
  connected : ∀ c ∈ b.all, Floods (f c)
  separate : ∀ c ∈ b.all, ∀ d ∈ b.all, ∀ p ∈ f c, ∀ q ∈ f d, p = q ∨ UnitAdj p q → c = d
  inputs : ∀ h ∈ b.holes, Adjacent f (b.parent h) (pos h)
  outputs : ∀ h ∈ b.holes, ∀ c ∈ b.ports h, Adjacent f c (pos h)
  classify : ∀ q ∉ b.Pts f, (b.touches f q).card < 3 ∨
    ∃ h ∈ b.holes, b.touches f q ⊆ b.ports h

variable {b : Board C H} {f : C → Finset Pt} {pos : H → Pt}

private theorem flood_of_reachable {s : Finset Pt} {r : Pt → Prop} (hc : ClosedOn s r)
    {p q : {a // a ∈ s}} (h : (unitGraph s).Reachable p q) (hp : r p.val) : r q.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hp
  | @tail u v _ huv ih => exact hc u.val u.property v.val v.property huv ih

private theorem connected_of_floods {s : Finset Pt} (hs : s.Nonempty) (hf : Floods s) :
    (unitGraph s).Connected := by
  obtain ⟨p, hp⟩ := hs
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let r (q : Pt) := ∃ hq : q ∈ s, (unitGraph s).Reachable ⟨p, hp⟩ ⟨q, hq⟩
  have hc : ClosedOn s r := by
    rintro a ha z hz hadj ⟨_, hr⟩
    exact ⟨hz, hr.trans (SimpleGraph.Adj.reachable (G := unitGraph s) hadj)⟩
  exact ⟨⟨p, hp⟩, fun q => (hf r hc p hp ⟨hp, .rfl⟩ q.val q.property).choose_spec⟩

/-- A drawing of a correct board has one component for each label and one for the root. -/
theorem Drawing.componentCount (g : Drawing b f pos) (hb : b.Correct) :
    Nat.card (unitGraph (b.Pts f)).ConnectedComponent = b.labels.card + 1 := by
  classical
  have hp (c : {c // c ∈ b.all}) : ∃ p : {p // p ∈ b.Pts f}, p.val ∈ f c.val := by
    obtain ⟨p, hp⟩ := g.nonempty c.val c.property
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨_, c.property, hp⟩⟩, hp⟩
  choose p hp using hp
  let G := unitGraph (b.Pts f)
  let a (c : {c // c ∈ b.all}) := G.connectedComponentMk (p c)
  have hinj : Function.Injective a := by
    intro c d hcd
    have hm : ClosedOn (b.Pts f) (fun z => z ∈ f c.val) := by
      intro u _ v hv e hu
      obtain ⟨l, hl, hvl⟩ := Finset.mem_biUnion.mp hv
      have h := g.separate c.val c.property l hl u hu v hvl (Or.inr e)
      rwa [h]
    have hd := flood_of_reachable hm (SimpleGraph.ConnectedComponent.exact hcd) (hp c)
    exact Subtype.ext (g.separate _ c.property _ d.property _ hd _ (hp d) (Or.inl rfl))
  have hsurj : Function.Surjective a := by
    intro z
    induction z using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp u.property
      let d : {c // c ∈ b.all} := ⟨c, hc⟩
      refine ⟨d, SimpleGraph.ConnectedComponent.sound ?_⟩
      let r (v : Pt) := ∃ hv : v ∈ b.Pts f, G.Reachable (p d) ⟨v, hv⟩
      have hm : ClosedOn (f c) r := by
        rintro v _ w hw e ⟨_, hr⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨_, hc, hw⟩, hr.trans (SimpleGraph.Adj.reachable (G := G) e)⟩
      exact (g.connected c hc r hm _ (hp d) ⟨_, .rfl⟩ _ hu).choose_spec
  rw [← Nat.card_congr (Equiv.ofBijective a ⟨hinj, hsurj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, all, Finset.card_insert_of_notMem hb.outside]

private theorem cover_card {s : Finset H} (hb : b.Correct) (hs : s ⊆ b.holes)
    (hu : ∀ c ∈ b.labels, ∃! h, h ∈ s ∧ c ∈ b.ports h) : b.labels.card = 3 * s.card := by
  have disj : (s : Set H).PairwiseDisjoint b.ports := by
    intro h hh k hk hne
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    exact hne ((hu _ (hb.subset _ (hs hh) hc)).unique ⟨hh, hc⟩ ⟨hk, hc'⟩)
  have heq : b.labels = s.biUnion b.ports := by
    ext c
    simp only [Finset.mem_biUnion]
    exact ⟨fun hc => (hu _ hc).exists, by rintro ⟨h, hh, hc⟩; exact hb.subset _ (hs hh) hc⟩
  rw [heq, Finset.card_biUnion disj, Finset.sum_congr rfl (fun h hh => hb.three _ (hs hh)),
    Finset.sum_const, smul_eq_mul, mul_comm]

private theorem realize (g : Drawing b f pos) (hb : b.Correct) {s : Finset H} (hs : s ⊆ b.holes)
    (hu : ∀ c ∈ b.labels, ∃! h, h ∈ s ∧ c ∈ b.ports h) :
    (unitGraph (b.Pts f ∪ s.image pos)).Connected := by
  let z := b.Pts f ∪ s.image pos
  have sub (c : C) (hc : c ∈ b.all) : f c ⊆ z := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hc, hp⟩)
  have hroot : b.root ∈ b.all := Finset.mem_insert_self ..
  obtain ⟨p, hp⟩ := g.nonempty _ hroot
  have hpz := sub _ hroot hp
  have allOf (r : Pt → Prop) (hr : ClosedOn z r) (hrp : r p) : ∀ q ∈ z, r q := by
    have mem (h : H) (hh : h ∈ s) : pos h ∈ z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem pos hh)
    have fill (c : C) (hc : c ∈ b.all) : ∀ a ∈ f c, r a → ∀ q ∈ f c, r q := by
      apply g.connected _ hc r
      exact fun a ha v hv => hr a (sub _ hc ha) v (sub _ hc hv)
    have done (n : ℕ) : ∀ c ∈ b.all, b.rank c < n → ∀ q ∈ f c, r q := by
      induction n with
      | zero => intro c _ h; omega
      | succ n ih =>
        intro c hc hn
        rcases Finset.mem_insert.mp hc with h | hc'
        · subst c; exact fill _ hroot p hp hrp
        obtain ⟨h, ⟨hh, hch⟩, _⟩ := hu c hc'
        have hm := hb.parent_mem h (hs hh)
        obtain ⟨u, hpu, htu⟩ := g.inputs h (hs hh)
        obtain ⟨v, hpv, htv⟩ := g.outputs h (hs hh) c hch
        have hru := ih _ hm (by have := hb.lower _ (hs hh) _ hch; omega) u hpu
        have hrh := hr _ (sub _ hm hpu) _ (mem h hh) htu hru
        exact fill _ hc v hpv (hr _ (mem _ hh) _ (sub _ hc hpv) (unitAdj_comm.mp htv) hrh)
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.mp hq
      exact done _ c hc (Nat.lt_succ_self _) q hqc
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u, hu', htu⟩ := g.inputs h (hs hh)
    have hm := hb.parent_mem h (hs hh)
    exact hr _ (sub _ hm hu') _ (mem h hh) htu (done _ _ hm (Nat.lt_succ_self _) u hu')
  apply connected_of_floods ⟨p, hpz⟩
  intro r hr q hq hrq
  apply allOf r hr
  by_contra hnr
  exact allOf (fun a => ¬ r a) (fun a ha u hu e hn hu' =>
    hn (hr u hu a ha (unitAdj_comm.mp e) hu')) hnr q hq hrq

private theorem hit_all (g : Drawing b f pos) (hb : b.Correct) {s : Finset Pt}
    (hc : (unitGraph (b.Pts f ∪ s)).Connected) :
    b.labels ⊆ (s \ b.Pts f).biUnion (b.touches f) := by
  classical
  intro c hcl
  let d := b.test c
  have hd : d ∈ b.labels := hb.test_mem c hcl
  have hd' : d ∈ b.all := Finset.mem_insert_of_mem hd
  by_contra hmiss
  have hstay : ClosedOn (b.Pts f ∪ s) (fun p => p ∈ f d) := by
    intro p _ q hq hu hp
    by_cases hmem : q ∈ b.Pts f
    · obtain ⟨l, hl, hql⟩ := Finset.mem_biUnion.mp hmem
      have he := g.separate d hd' l hl p hp q hql (Or.inr hu)
      rwa [he]
    · exact (hmiss (Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hq).resolve_left hmem, hmem⟩,
        Finset.mem_filter.mpr ⟨hcl, p, hp, hu⟩⟩)).elim
  have hr : b.root ∈ b.all := Finset.mem_insert_self ..
  obtain ⟨p, hp⟩ := g.nonempty d hd'
  obtain ⟨q, hq⟩ := g.nonempty _ hr
  have h (a : C) (ha : a ∈ b.all) (u : Pt) (hu : u ∈ f a) : u ∈ b.Pts f ∪ s :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, ha, hu⟩)
  have hqd := flood_of_reachable hstay (hc.preconnected ⟨p, h _ hd' p hp⟩ ⟨q, h _ hr q hq⟩) hp
  have he := g.separate d hd' b.root hr q hqd q hq (Or.inl rfl)
  exact hb.outside (he ▸ hd)

private theorem exact_of_card {t : Finset H} (hb : b.Correct) (ht : t ⊆ b.holes)
    (hm : 3 * t.card ≤ b.labels.card) (h : b.labels ⊆ t.biUnion b.ports) : b.Solved := by
  classical
  let count (c : C) := (t.filter (fun u => c ∈ b.ports u)).card
  have pos (c : C) (hc : c ∈ b.labels) : 1 ≤ count c := by
    obtain ⟨u, hu, hcu⟩ := Finset.mem_biUnion.mp (h hc)
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hcu⟩⟩
  have count_sum : ∑ c ∈ b.labels, count c = 3 * t.card := by
    have expr (c : C) : count c = ∑ u ∈ t, if c ∈ b.ports u then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    simp only [expr]
    rw [Finset.sum_comm]
    have e (u : H) (hu : u ∈ t) : (∑ c ∈ b.labels, if c ∈ b.ports u then 1 else 0) = 3 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
        (hb.subset _ (ht hu)), hb.three _ (ht hu)]
    rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨t, ht, fun c hc => ?_⟩
  have one : count c = 1 := by
    by_contra hn
    have hlt : (∑ _c ∈ b.labels, 1) < ∑ c ∈ b.labels, count c :=
      Finset.sum_lt_sum pos ⟨c, hc, lt_of_le_of_ne (pos _ hc) (Ne.symm hn)⟩
    rw [count_sum, Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  simpa only [count, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using one

/-- A correct board with `3 m` labels is solved iff at most `m` points can connect its drawing. -/
theorem Drawing.solved_iff (g : Drawing b f pos) (hb : b.Correct) {m : ℕ}
    (hm : b.labels.card = 3 * m) :
    b.Solved ↔ ∃ s : Finset Pt, s.card ≤ m ∧ (unitGraph (b.Pts f ∪ s)).Connected := by
  classical
  constructor
  · rintro ⟨t, ht, hu⟩
    have := cover_card hb ht hu
    exact ⟨_, Finset.card_image_le.trans (by omega), realize g hb ht hu⟩
  rintro ⟨s, hs, hc⟩
  let u := s \ b.Pts f
  have hcover := hit_all g hb hc
  have hsize : u.card ≤ m := (Finset.card_le_card Finset.sdiff_subset).trans hs
  have cap (q : Pt) (hq : q ∈ u) : (b.touches f q).card ≤ 3 := by
    rcases g.classify q (Finset.mem_sdiff.mp hq).2 with hlt | ⟨h, hh, hh'⟩
    · exact hlt.le
    · exact (Finset.card_le_card hh').trans (hb.three h hh).le
  have exists_hole (q : Pt) (hq : q ∈ u) : ∃ h ∈ b.holes, b.touches f q ⊆ b.ports h := by
    refine (g.classify q (Finset.mem_sdiff.mp hq).2).resolve_left ?_
    intro hlt
    have h1 := Finset.card_le_card hcover
    have h2 : (u.biUnion (b.touches f)).card ≤ ∑ z ∈ u, (b.touches f z).card :=
      Finset.card_biUnion_le
    have h3 : (∑ z ∈ u, (b.touches f z).card) < ∑ _ ∈ u, 3 :=
      Finset.sum_lt_sum cap ⟨_, hq, hlt⟩
    rw [Finset.sum_const, smul_eq_mul] at h3
    change b.labels.card ≤ (u.biUnion (b.touches f)).card at h1
    omega
  let k (q : {q // q ∈ u}) := (exists_hole q.val q.property).choose
  have hk (q : {q // q ∈ u}) : k q ∈ b.holes ∧ b.touches f q.val ⊆ b.ports (k q) :=
    (exists_hole q.val q.property).choose_spec
  apply exact_of_card (t := u.attach.image k) hb
  · intro h hh
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh
    exact (hk q).1
  · have := Finset.card_image_le (s := u.attach) (f := k)
    rw [Finset.card_attach] at this
    omega
  · intro c hc'
    obtain ⟨q, hq, hqc⟩ := Finset.mem_biUnion.mp (hcover hc')
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem k (Finset.mem_attach u ⟨q, hq⟩),
      (hk ⟨q, hq⟩).2 hqc⟩

end Board
end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal
