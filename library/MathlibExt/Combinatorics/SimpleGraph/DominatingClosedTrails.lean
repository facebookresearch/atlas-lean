/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Chain

/-!
# Dominating closed trails and line-graph cycles

An original edge may appear in a line-graph tour just because the tour stays at one of
its endpoints. Keeping these stationary steps separate from actual traversals also handles stars.
-/
namespace SimpleGraph.LineTrails
open SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

/-- **Edges met by a walk.** An edge is met when at least one of its endpoints occurs on
the walk. The edge need not be traversed. In particular the empty walk at a vertex meets
all edges incident to that vertex.

Source: Ekstein and Kulhánková, [*Hamiltonian paths in iterated line graphs*, §2, p. 2](https://arxiv.org/pdf/2507.22596v3#page=2), defining domination by a trail. -/
public def Meets {a b : V} (p : G.Walk a b) (e : G.edgeSet) : Prop :=
  ∃ x ∈ p.support, x ∈ e.val

private inductive Route (G : SimpleGraph V) : V → V → List G.edgeSet → Type _ where
  | nil (v) : Route G v v []
  | step {v w z : V} {l} (e : G.edgeSet) (hv : v ∈ e.val) (hw : w ∈ e.val)
      (t : Route G w z l) : Route G v z (e :: l)
private def Route.stops {v w l} : Route G v w l → List V
  | .nil a => [a]
  | @Route.step _ _ a _ _ _ _ _ _ t => a :: t.stops

private lemma Route.label_met {v w l} (t : Route G v w l) {e} (he : e ∈ l) :
    ∃ x ∈ t.stops, x ∈ e.val := by
  induction t with
  | nil => simp at he
  | @step a b z l f ha hb t ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, h, k⟩ := ih he; exact ⟨x, List.mem_cons_of_mem _ h, k⟩

-- Skip a stationary step; every nonstationary step identifies its edge uniquely.
private lemma Route.compress {v w l} (t : Route G v w l) : ∃ p : G.Walk v w,
    p.edges.Sublist (l.map Subtype.val) ∧ ∀ x, x ∈ t.stops ↔ x ∈ p.support := by
  induction t with
  | nil a => exact ⟨.nil, List.Sublist.refl _, fun _ => Iff.rfl⟩
  | @step a b z l e ha hb t ih =>
    obtain ⟨p, edges, vis⟩ := ih
    by_cases eq : a = b
    · subst b; refine ⟨p, edges.cons _, fun x => ?_⟩
      change x ∈ a :: t.stops ↔ _; simp only [List.mem_cons, vis]
      exact or_iff_right_of_imp (fun h => h ▸ p.start_mem_support)
    · have val := (Sym2.mem_and_mem_iff eq).mp ⟨ha, hb⟩
      have adj : G.Adj a b := by have h := e.prop; rw [val] at h; exact h
      refine ⟨.cons adj p, ?_, fun x => ?_⟩
      · rw [edges_cons, List.map_cons, ← val]; exact edges.cons_cons _
      · simp only [Route.stops, support_cons, List.mem_cons, vis]

private def labels {v w : V} : G.Walk v w → List G.edgeSet
  | .nil => []
  | @Walk.cons _ _ a b _ e p => ⟨s(a, b), e⟩ :: labels p
private lemma labels_val {v w : V} (p : G.Walk v w) : (labels p).map Subtype.val = p.edges := by
  induction p with | nil => rfl | cons _ _ ih => simp [labels, ih]
private def schedule {v w : V} (p : G.Walk v w) : Route G v w (labels p) :=
  match p with
  | .nil => .nil _
  | .cons e q => .step ⟨_, e⟩ (Sym2.mem_mk_left ..) (Sym2.mem_mk_right ..) (schedule q)
private lemma stops_schedule {v w : V} (p : G.Walk v w) : (schedule p).stops = p.support := by
  induction p with | nil => rfl | cons _ _ ih => simp [schedule, Route.stops, ih]

private lemma Route.insertLabel {a b l} (t : Route G a b l) (e : G.edgeSet) {x}
    (hx : x ∈ t.stops) (inc : x ∈ e.val) :
    ∃ (k : List G.edgeSet) (s : Route G a b k), k.Perm (e :: l) ∧ t.stops ⊆ s.stops := by
  induction t with
  | nil a =>
    have eq : x = a := by simpa [Route.stops] using hx
    subst x; exact ⟨_, .step e inc inc (.nil _), .refl _, by simp [Route.stops]⟩
  | @step a c b l f ha hc t ih =>
    rcases List.mem_cons.mp hx with eq | hx
    · subst x; exact ⟨_, .step e inc inc (.step f ha hc t), .refl _, List.subset_cons_self _ _⟩
    · obtain ⟨k, s, perm, sub⟩ := ih hx
      exact ⟨_, .step f ha hc s, (perm.cons f).trans (.swap _ _ _), List.cons_subset_cons _ sub⟩

private lemma Route.saturate {a b l} (t : Route G a b l) (extra : List G.edgeSet)
    (met : ∀ e ∈ extra, ∃ x ∈ t.stops, x ∈ e.val) :
    ∃ (k : List G.edgeSet) (_ : Route G a b k), k.Perm (extra ++ l) := by
  induction extra generalizing l with
  | nil => exact ⟨_, t, .refl _⟩
  | cons e rest ih =>
    obtain ⟨x, hx, inc⟩ := met e List.mem_cons_self
    obtain ⟨k, s, perm, sub⟩ := t.insertLabel e hx inc
    obtain ⟨j, q, p⟩ := ih s (fun f hf => by
      obtain ⟨y, hy, h⟩ := met f (List.mem_cons_of_mem _ hf); exact ⟨y, sub hy, h⟩)
    exact ⟨_, q, p.trans ((perm.append_left rest).trans (List.perm_middle ..))⟩

private abbrev Meet (e f : G.edgeSet) := ∃ x, x ∈ e.val ∧ x ∈ f.val
private lemma Route.chain {a b l} (t : Route G a b l) {f g : G.edgeSet}
    (ha : a ∈ f.val) (hb : b ∈ g.val) : (f :: (l ++ [g])).IsChain Meet := by
  induction t generalizing f with
  | nil => exact List.isChain_pair.mpr ⟨_, ha, hb⟩
  | step e he hk t ih => exact List.isChain_cons_cons.mpr ⟨⟨_, ha, he⟩, ih hk hb⟩

private lemma route_of_line_walk {f g : G.edgeSet} (p : G.lineGraph.Walk f g) {x y : V}
    (hx : x ∈ f.val) (hy : y ∈ g.val) : Nonempty (Route G x y p.support) := by
  induction p generalizing x with
  | nil => exact ⟨.step _ hx hy (.nil y)⟩
  | cons adj q ih =>
    obtain ⟨_, z, he, hf⟩ := G.lineGraph_adj_iff_exists.mp adj
    obtain ⟨t⟩ := ih hf hy; exact ⟨.step _ hx he t⟩

private lemma Route.cycle {a l} (t : Route G a a l) (nd : l.Nodup) (three : 3 ≤ l.length) :
    ∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ c.length = l.length ∧
      ∀ f, f ∈ c.support ↔ f ∈ l := by
  classical
  cases t with
  | nil => simp at three
  | @step _ b _ l e h he tail =>
    let word := e :: (l ++ [e])
    have perm : (l ++ [e]).Perm (e :: l) := List.perm_append_comm
    have n := perm.nodup_iff.mpr nd
    have chain := tail.chain he h
    have ne : word.IsChain (· ≠ ·) := by
      cases l with
      | nil => simp at three
      | cons f fs =>
        apply List.isChain_cons_cons.mpr; refine ⟨?_, n.isChain⟩
        exact fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)
    have adj : word.IsChain G.lineGraph.Adj := by
      rw [List.isChain_iff_getElem] at ne chain ⊢
      intro i bound; exact G.lineGraph_adj_iff_exists.mpr ⟨ne i bound, chain i bound⟩
    have nonempty : word ≠ [] := by simp [word]
    have last : word.getLast nonempty = e := List.getLast_append_singleton (e :: l)
    let q := Walk.ofSupport word nonempty adj
    let c : G.lineGraph.Walk e e := q.copy rfl last
    have support : c.support = word :=
      (q.support_copy rfl last).trans (Walk.support_ofSupport nonempty adj)
    have len : c.length = (e :: l).length :=
      (q.length_copy rfl last).trans ((Walk.length_ofSupport nonempty adj).trans (by simp [word]))
    have notnil : ¬c.Nil := (Walk.not_nil_iff_lt_length).mpr (by omega)
    refine ⟨e, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, len, ?_⟩
    · rw [Walk.isPath_def, c.support_tail_of_not_nil notnil, support]; exact n
    · intro f; rw [support]; simp [word, or_comm]

private lemma from_cycle {e : G.edgeSet} (c : G.lineGraph.Walk e e) (hc : c.IsCycle) :
    ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧ (∀ f ∈ labels p, f ∈ c.support) ∧
      ∀ f ∈ c.support, Meets p f := by
  classical
  cases c with
  | nil => exact (hc.not_nil .nil).elim
  | @cons _ f _ edge q =>
    obtain ⟨_, x, he, hf⟩ := G.lineGraph_adj_iff_exists.mp edge
    obtain ⟨route⟩ := route_of_line_walk q hf he
    obtain ⟨p, sub, vis⟩ := route.compress
    have nd : q.support.Nodup := by
      rw [← q.support_copy q.getVert_zero.symm rfl, ← Walk.tail_cons edge q]
      exact hc.isPath_tail.support_nodup
    have mem (g : G.edgeSet) : g ∈ (Walk.cons edge q).support ↔ g ∈ q.support := by
      simp only [Walk.support_cons, List.mem_cons]
      exact or_iff_right_of_imp (fun h => h ▸ q.end_mem_support)
    refine ⟨x, p, ⟨sub.nodup (nd.map Subtype.val_injective)⟩, ?_, ?_⟩
    · intro g hg; apply (mem g).mpr
      have val : g.val ∈ p.edges := labels_val p ▸ List.mem_map_of_mem hg
      obtain ⟨g', hg', eq⟩ := List.mem_map.mp (sub.subset val); exact Subtype.ext eq ▸ hg'
    · intro g hg; obtain ⟨z, hz, h⟩ := route.label_met ((mem g).mp hg); exact ⟨z, (vis z).mp hz, h⟩

private lemma extend_on [DecidableEq G.edgeSet] {a : V} (p : G.Walk a a) (trail : p.IsTrail)
    (S : Finset G.edgeSet) (used : ∀ e ∈ labels p, e ∈ S) (met : ∀ e ∈ S, Meets p e) :
    ∃ (l : List G.edgeSet) (_ : Route G a a l), l.Nodup ∧ l.toFinset = S := by
  let old := labels p; let extra := (S \ old.toFinset).toList
  have n : old.Nodup := List.Nodup.of_map Subtype.val (by rw [labels_val]; exact trail.edges_nodup)
  have h (e : G.edgeSet) : e ∈ extra ↔ e ∈ S ∧ e ∉ old := by simp [extra]
  obtain ⟨l, t, perm⟩ := (schedule p).saturate extra (fun e he => by
    obtain ⟨x, hx, inc⟩ := met e ((h e).mp he).1; exact ⟨x, (stops_schedule p).symm ▸ hx, inc⟩)
  refine ⟨l, t, perm.nodup_iff.mpr (List.nodup_append.mpr ⟨Finset.nodup_toList _, n, ?_⟩), ?_⟩
  · intro e he f hf eq; exact ((h e).mp he).2 (eq ▸ hf)
  · ext e; rw [List.mem_toFinset, perm.mem_iff, List.mem_append, h]
    change (e ∈ S ∧ e ∉ old) ∨ e ∈ old ↔ e ∈ S
    by_cases m : e ∈ old
    · exact iff_of_true (Or.inr m) (used e m)
    · simp [m]

/-- **Prescribed edges of a line-graph cycle.** A finite set of at least three original edges
is exactly the vertex set of a cycle in the line graph if and only if a closed trail using
only edges of the set meets every edge in it. The trail may have length zero, and the host
graph need not be connected.

Source: Harary and Nash-Williams, *On eulerian and hamiltonian graphs and line graphs* (1965), as restated by Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the whole-graph criterion.
This edge-restricted form, with exact support, is not stated there and is proved here. -/
public theorem exact_support (S : Finset G.edgeSet) (three : 3 ≤ S.card) :
    (∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ ∀ f, f ∈ c.support ↔ f ∈ S) ↔
      ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧
        (∀ f : G.edgeSet, f.val ∈ p.edges → f ∈ S) ∧ ∀ f ∈ S, Meets p f := by
  classical
  have in_labels {a b} (p : G.Walk a b) (e : G.edgeSet) : e ∈ labels p ↔ e.val ∈ p.edges := by
    rw [← labels_val p, List.mem_map]; constructor
    · intro h; exact ⟨e, h, rfl⟩
    · rintro ⟨f, h, eq⟩; exact Subtype.ext eq ▸ h
  constructor
  · rintro ⟨e, c, hc, supp⟩; obtain ⟨a, p, trail, used, met⟩ := from_cycle c hc
    exact ⟨a, p, trail, fun f hf => (supp f).mp (used _ ((in_labels p f).mpr hf)),
      fun f hf => met _ ((supp f).mpr hf)⟩
  · rintro ⟨a, p, trail, used, met⟩
    obtain ⟨l, t, nd, eq⟩ := extend_on p trail S (fun f hf => used f ((in_labels p f).mp hf)) met
    have len : l.length = S.card :=
      (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)
    obtain ⟨e, c, hc, _, vis⟩ := t.cycle nd (by omega)
    exact ⟨e, c, hc, fun f => (vis f).trans (by rw [← eq, List.mem_toFinset])⟩

/-- **Harary–Nash-Williams line-graph theorem.** With at least three edges, the line graph is
Hamiltonian exactly when the original graph has a closed trail whose vertices meet every edge.
A walk of length zero at a vertex is allowed and works when that vertex meets all edges.
Finiteness is required only of the edge set.

Source: F. Harary and C. St. J. A. Nash-Williams, *On eulerian and hamiltonian graphs and line graphs*, Canad. Math. Bull. 8 (1965), 701–710; restated in Ekstein and Kulhánková, [Theorem 3, p. 5 and the domination convention, p. 2](https://arxiv.org/pdf/2507.22596v3#page=5).
The explicit length-zero convention and the version for an infinite vertex set with finitely
many edges are not stated there and are proved here. -/
public theorem hamiltonian_iff [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (three : 3 ≤ Fintype.card G.edgeSet) :
    G.lineGraph.IsHamiltonian ↔ ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧ ∀ f, Meets p f := by
  classical
  have h := exact_support (G := G) Finset.univ three
  constructor
  · intro ham; obtain ⟨e, c, hc⟩ := ham (by omega)
    obtain ⟨a, p, tr, _, m⟩ := h.mp
      ⟨e, c, hc.isCycle, fun f => iff_of_true (hc.mem_support f) (Finset.mem_univ _)⟩
    exact ⟨a, p, tr, fun f => m f (Finset.mem_univ _)⟩
  · rintro ⟨a, p, tr, m⟩
    obtain ⟨e, c, hc, supp⟩ := h.mpr
      ⟨a, p, tr, fun _ _ => Finset.mem_univ _, fun f _ => m f⟩
    exact (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hc, fun f => (supp f).mpr (Finset.mem_univ _)⟩).isHamiltonian

/-- **Nontrivial circuit or common endpoint.** With a finite set of at least three edges, the
line graph is Hamiltonian exactly when one vertex meets all edges or a nonempty circuit meets
all edges.
The first alternative cannot in general be dropped: a star has no nonempty circuit.

Source: Ekstein and Kulhánková, [§2, p. 2 and Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the dominating-closed-trail criterion. The split into a common endpoint or a nonempty
circuit is not stated there and is proved here. -/
public theorem circuit_or_center [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (three : 3 ≤ Fintype.card G.edgeSet) : G.lineGraph.IsHamiltonian ↔
      (∃ a : V, ∀ e : G.edgeSet, a ∈ e.val) ∨
      ∃ (a : V) (p : G.Walk a a), p.IsCircuit ∧ ∀ e, Meets p e := by
  rw [hamiltonian_iff three]; constructor
  · rintro ⟨a, p, tr, met⟩; by_cases nil : p = .nil
    · exact Or.inl ⟨a, fun e => by simpa [nil, Meets] using met e⟩
    · exact Or.inr ⟨a, p, ⟨tr, nil⟩, met⟩
  · rintro (⟨a, h⟩ | ⟨a, p, tr, met⟩)
    · exact ⟨a, .nil, by simp, fun e => ⟨a, by simp, h e⟩⟩
    · exact ⟨a, p, tr.isTrail, met⟩

/-- **Covered edges of a walk.** Enumerate the original edges met by at least one vertex on
the walk, including edges that were not traversed. Each edge is counted only once.

Source: Ekstein and Kulhánková, [§2, p. 2 and Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=2), for domination of edges by a trail. -/
@[expose] public def covered [Fintype G.edgeSet] [DecidableEq V] {a b : V} (p : G.Walk a b) :
    Finset G.edgeSet :=
  Finset.univ.filter fun e => p.support.any (fun x => decide (x ∈ e.val))

/-- **Membership in the covered-edge set.** An edge is counted by the finite enumeration
exactly when at least one of its endpoints lies on the given walk.

Source: Ekstein and Kulhánková, [§2, p. 2](https://arxiv.org/pdf/2507.22596v3#page=2), for edge domination. -/
public theorem mem_covered [Fintype G.edgeSet] [DecidableEq V] {a b : V} (p : G.Walk a b)
    (e : G.edgeSet) :
    e ∈ covered p ↔ Meets p e := by simp [covered, Meets]
private lemma used_covered [Fintype G.edgeSet] [DecidableEq V] {a b : V} (p : G.Walk a b) :
    ∀ e ∈ labels p, e ∈ covered p := by
  intro e he; rw [mem_covered]; obtain ⟨x, h, hx⟩ := (schedule p).label_met he
  exact ⟨x, stops_schedule p ▸ h, hx⟩
private lemma used_card [DecidableEq G.edgeSet] {a b : V} (p : G.Walk a b) (tr : p.IsTrail) :
    (labels p).toFinset.card = p.length := by
  have n := List.Nodup.of_map Subtype.val
    (by rw [labels_val]; exact tr.edges_nodup : (List.map Subtype.val (labels p)).Nodup)
  rw [List.toFinset_card_of_nodup n, ← p.length_edges, ← labels_val, List.length_map]
private lemma cycle_set {A : Type*} {F : SimpleGraph A} {e : A} (c : F.Walk e e) (hc : c.IsCycle) :
    ∃ S : Finset A, S.card = c.length ∧ ∀ f, f ∈ c.support ↔ f ∈ S := by
  classical
  refine ⟨c.support.tail.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support]; omega
  · intro f; rw [List.mem_toFinset]; constructor
    · intro h; rw [← c.cons_support_tail hc.not_nil] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact c.end_mem_tail_support hc.not_nil
      · exact c.support_tail_of_not_nil hc.not_nil ▸ h
    · exact List.mem_of_mem_tail
private lemma length_of_support {A : Type*} {F : SimpleGraph A} {e : A}
    (c : F.Walk e e) (hc : c.IsCycle) {S : Finset A} (h : ∀ f, f ∈ c.support ↔ f ∈ S) :
    c.length = S.card := by
  obtain ⟨T, card, mem⟩ := cycle_set c hc
  have eq : T = S := Finset.ext fun f => (mem f).symm.trans (h f); rw [← card, eq]

/-- **Cycle-length spectrum of the line graph.** There is a cycle of length $k$ precisely
when $3\le k$ and some closed trail of length at most $k$ meets at least $k$ distinct edges.
In particular a single trail realizes every integer in the interval from the larger of three
and its length through its covered-edge count.

Source: Harary–Nash-Williams as restated in Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for Hamiltonicity. The length statement is not stated there and is proved here from the
edge-restricted criterion. -/
public theorem length_iff [Fintype G.edgeSet] [DecidableEq V] (k : ℕ) :
    (∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ c.length = k) ↔
      3 ≤ k ∧ ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧ p.length ≤ k ∧ k ≤ (covered p).card := by
  classical
  constructor
  · rintro ⟨e, c, hc, rfl⟩; obtain ⟨S, size, mem⟩ := cycle_set c hc
    obtain ⟨a, p, tr, used, met⟩ := (exact_support S (size ▸ hc.three_le_length)).mp ⟨e, c, hc, mem⟩
    refine ⟨hc.three_le_length, a, p, tr, ?_, ?_⟩
    · rw [← size, ← used_card p tr]; apply Finset.card_le_card; intro f hf; apply used
      rw [← labels_val]; exact List.mem_map_of_mem (List.mem_toFinset.mp hf)
    · rw [← size]; exact Finset.card_le_card fun f hf => (mem_covered p f).mpr (met f hf)
  · rintro ⟨three, a, p, tr, lo, hi⟩
    have sub : (labels p).toFinset ⊆ covered p :=
      fun e he => used_covered p e (List.mem_toFinset.mp he)
    obtain ⟨S, used, inside, size⟩ := Finset.exists_subsuperset_card_eq sub
      (by simpa only [used_card p tr] using lo) hi
    have allowed (f : G.edgeSet) (hf : f.val ∈ p.edges) : f ∈ S := by
      rw [← labels_val] at hf; obtain ⟨g, hg, eq⟩ := List.mem_map.mp hf
      exact Subtype.ext eq ▸ used (List.mem_toFinset.mpr hg)
    obtain ⟨e, c, hc, mem⟩ := (exact_support S (by omega)).mpr
      ⟨a, p, tr, allowed, fun f hf => (mem_covered p f).mp (inside hf)⟩
    exact ⟨e, c, hc, (length_of_support c hc mem).trans size⟩

private lemma acyclic_nil (forest : G.IsAcyclic) {a : V} {p : G.Walk a a} (tr : p.IsTrail) :
    p = .nil :=
  Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp ((forest.isPath_iff_isTrail p).mpr tr))

/-- **Cycles in the line graph of a forest.** A finite set of edges is the exact vertex set
of a cycle in the line graph of an acyclic graph if and only if it contains at least three
edges and all of them have a common endpoint. There is no finiteness assumption on the forest.

Source: Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the underlying closed-trail criterion. The acyclic specialization is not stated there
and is proved here. -/
public theorem forest_support (forest : G.IsAcyclic) (S : Finset G.edgeSet) :
    (∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ ∀ f, f ∈ c.support ↔ f ∈ S) ↔
      3 ≤ S.card ∧ ∃ a : V, ∀ f ∈ S, a ∈ f.val := by
  classical
  constructor
  · rintro ⟨e, c, hc, m⟩; have size := length_of_support c hc m
    have h3 : 3 ≤ S.card := size ▸ hc.three_le_length
    obtain ⟨a, p, tr, _, met⟩ := (exact_support S h3).mp ⟨e, c, hc, m⟩
    have nil := acyclic_nil forest tr
    exact ⟨h3, a, fun f hf => by simpa [nil, Meets] using met f hf⟩
  · rintro ⟨h3, a, h⟩; apply (exact_support S h3).mpr
    exact ⟨a, .nil, by simp, by simp, fun f hf => ⟨a, by simp, h f hf⟩⟩

/-- **Hamiltonian line graphs of forests.** For a forest with a finite set of at least three
edges, its line graph is Hamiltonian exactly when one vertex is incident to every edge.
Isolated vertices outside that star are immaterial.

Source: Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the closed-trail criterion. The specialization to forests is not stated there and is
proved here. -/
public theorem forest_hamiltonian [Fintype G.edgeSet] [DecidableEq G.edgeSet] (forest : G.IsAcyclic)
    (three : 3 ≤ Fintype.card G.edgeSet) :
    G.lineGraph.IsHamiltonian ↔ ∃ a : V, ∀ e : G.edgeSet, a ∈ e.val := by
  rw [hamiltonian_iff three]; constructor
  · rintro ⟨a, p, tr, met⟩
    have nil := acyclic_nil forest tr
    exact ⟨a, fun e => by simpa [nil, Meets] using met e⟩
  · rintro ⟨a, h⟩; exact ⟨a, .nil, by simp, fun e => ⟨a, by simp, h e⟩⟩

private lemma covered_nil [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (a : V) :
    (covered (.nil : G.Walk a a)).card = G.degree a := by
  classical
  let s := covered (.nil : G.Walk a a)
  have eq : s.map (Function.Embedding.subtype (fun e => e ∈ G.edgeSet)) = G.incidenceFinset a := by
    ext f; rw [Finset.mem_map, G.mem_incidenceFinset]; constructor
    · rintro ⟨e, he, rfl⟩; apply G.edge_mem_incidenceSet_iff.mpr
      simpa [s, mem_covered, Meets] using he
    · intro h; have mem := G.incidenceSet_subset a h
      refine ⟨⟨f, mem⟩, ?_, rfl⟩; apply (mem_covered _ _).mpr
      exact ⟨a, by simp, G.edge_mem_incidenceSet_iff.mp h⟩
  rw [← G.card_incidenceFinset_eq_degree, ← eq, Finset.card_map]

/-- **Degree test for cycle lengths in a finite forest's line graph.** A length $k$ occurs exactly
when $k\ge3$ and some original vertex has degree at least $k$. Thus all lengths from three
through the largest degree occur, and no others. Isolated vertices need no exceptions.

Source: Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the dominating-closed-trail criterion. The degree test for acyclic graphs is not stated
there and is proved here. -/
public theorem forest_length [Fintype V] [DecidableRel G.Adj]
    (forest : G.IsAcyclic) (k : ℕ) :
    (∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ c.length = k) ↔
      3 ≤ k ∧ ∃ a, k ≤ G.degree a := by
  classical
  rw [length_iff]; apply and_congr_right; intro _; constructor
  · rintro ⟨a, p, tr, _, hi⟩
    have nil := acyclic_nil forest tr
    exact ⟨a, by simpa only [nil, covered_nil] using hi⟩
  · rintro ⟨a, h⟩; exact ⟨a, .nil, by simp, by simp, by simpa only [covered_nil] using h⟩

/-- **Finite line-cycle spectrum from original walks.** Enumerate the closed walks up to
the original edge count, retain trails, and take the union of their admissible integer length
intervals. The result does not enumerate permutations of the line-graph vertices.

Source: Harary–Nash-Williams as restated in Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the original criterion. The enumeration uses the length version proved here. -/
@[expose] public def spectrum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset ℕ :=
  Finset.univ.biUnion fun a =>
    (G.finsetWalkLengthLT (Fintype.card G.edgeSet + 1) a a).biUnion fun p =>
      if p.edges.Nodup then Finset.Icc (max 3 p.length) (covered p).card else ∅

/-- **Correctness of the cycle spectrum enumeration.** The finite set returned by `spectrum`
contains $k$ if and only if the ordinary Mathlib line graph admits an actual cycle of length $k$.

Source: Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), for the Hamiltonian case. The correctness of the finite length test is proved here. -/
public theorem spectrum_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    k ∈ spectrum G ↔ ∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ c.length = k := by
  rw [length_iff]
  simp only [spectrum, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_finsetWalkLengthLT_iff]
  constructor
  · rintro ⟨a, p, _, mem⟩; split_ifs at mem with tr
    · exact ⟨(le_max_left ..).trans (Finset.mem_Icc.mp mem).1, a, p, ⟨tr⟩,
        (le_max_right ..).trans (Finset.mem_Icc.mp mem).1, (Finset.mem_Icc.mp mem).2⟩
    · simp at mem
  · rintro ⟨h, a, p, tr, lo, hi⟩; refine ⟨a, p, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (lo.trans (hi.trans (covered p).card_le_univ))
    · simp only [tr.edges_nodup, ↓reduceIte, Finset.mem_Icc]; exact ⟨max_le h lo, hi⟩

/-- **Line cycles with required and allowed edges.** Prescribe the length $k$, a set $A$ of
mandatory original edges, and a set $B$ of permitted ones. A line-graph cycle meeting these
conditions exists exactly when $k\ge3$ and there is a closed trail with the following property:
the union of $A$ and its traversed edges is contained in the permitted edges it meets, and
$k$ lies between the sizes of those two sets. Thus a certificate can have mandatory edges
which it only meets, rather than traverses.

Source: Ekstein and Kulhánková, [Theorem 3, p. 5](https://arxiv.org/pdf/2507.22596v3#page=5), restating Harary–Nash-Williams. This constrained selection criterion is not stated there and
is proved here from the exact-support form. -/
public theorem constrained [Fintype G.edgeSet] [DecidableEq V] (A B : Finset G.edgeSet) (k : ℕ) :
    (∃ (e : G.edgeSet) (c : G.lineGraph.Walk e e), c.IsCycle ∧ c.length = k ∧
      (∀ f ∈ A, f ∈ c.support) ∧ ∀ f ∈ c.support, f ∈ B) ↔
    3 ≤ k ∧ ∃ (a : V) (p : G.Walk a a), p.IsTrail ∧
      let lo := A ∪ Finset.univ.filter (fun e : G.edgeSet => e.val ∈ p.edges)
      let hi := B ∩ covered p
      lo ⊆ hi ∧ lo.card ≤ k ∧ k ≤ hi.card := by
  classical
  constructor
  · rintro ⟨e, c, hc, rfl, ha, hb⟩; obtain ⟨S, size, mem⟩ := cycle_set c hc
    obtain ⟨a, p, tr, use, meet⟩ := (exact_support S (size ▸ hc.three_le_length)).mp ⟨e, c, hc, mem⟩
    have lo : (A ∪ Finset.univ.filter (fun f : G.edgeSet => f.val ∈ p.edges)) ⊆ S := by
      intro f hf; rcases Finset.mem_union.mp hf with h | h
      · exact (mem f).mp (ha f h)
      · exact use f (Finset.mem_filter.mp h).2
    have hi : S ⊆ B ∩ covered p := fun f h => Finset.mem_inter.mpr
      ⟨hb f ((mem f).mpr h), (mem_covered p f).mpr (meet f h)⟩
    exact ⟨hc.three_le_length, a, p, tr, fun _ h => hi (lo h), size ▸ Finset.card_le_card lo,
      size ▸ Finset.card_le_card hi⟩
  · rintro ⟨three, a, p, tr, le, lower, upper⟩
    obtain ⟨S, lo, hi, sz⟩ := Finset.exists_subsuperset_card_eq le lower upper
    have use (f : G.edgeSet) (hf : f.val ∈ p.edges) : f ∈ S :=
      lo (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩))
    obtain ⟨e, c, hc, mem⟩ := (exact_support S (by omega)).mpr
      ⟨a, p, tr, use, fun f hf => (mem_covered p f).mp (Finset.mem_inter.mp (hi hf)).2⟩
    exact ⟨e, c, hc, (length_of_support c hc mem).trans sz,
      fun f hf => (mem f).mpr (lo (Finset.mem_union_left _ hf)),
      fun f hf => (Finset.mem_inter.mp (hi ((mem f).mp hf))).1⟩

end SimpleGraph.LineTrails
