/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Remove-then-move Vertex Nim with a loop at each vertex

The finite live set is separate from the ambient labels. `SimpleGraph` stores the non-loop
edges; every live vertex additionally has a loop. A drained vertex is not a legal destination.

Source: Eric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), arXiv v1, August 3, 2012, §1, Definition 1 and §4, proof of Proposition 9, p. 7. Published in *Theoretical Computer Science* 516 (2014), 20–27. Only the outcome classification is formalized, not a time bound.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LoopedVertexNim

open Finset SimpleGraph Relation

variable {V : Type*}

/-- **Deleting a vertex turns its surviving neighbors into a clique.**
For an undirected simple graph $G$ and deleted label $u$, remove all edges at $u$. Distinct
other labels are adjacent if they were adjacent before or were both neighbors of $u$. The
separate game rule retains a self loop at every live vertex.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §1, Definition 1 (rewiring upon deletion). -/
def shortcut (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj a b := a ≠ u ∧ b ≠ u ∧ a ≠ b ∧ (G.Adj a b ∨ G.Adj a u ∧ G.Adj u b)
  symm := ⟨fun _ _ ⟨ha, hb, hn, h⟩ => ⟨hb, ha, hn.symm,
    h.imp (fun e => e.symm) (fun e => ⟨e.2.symm, e.1.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- **Reachability by steps that stay in a specified live set.**
For an undirected simple graph $G$, finite label set $S$, and two labels, take the reflexive
transitive closure of adjacency with both endpoints in $S$. For labels of $S$ this is precisely
reachability in its induced graph; adding self loops does not change it.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (induced components); the live-set representation is used here. -/
def Linked (G : SimpleGraph V) (s : Finset V) :=
  ReflTransGen fun a b => a ∈ s ∧ b ∈ s ∧ G.Adj a b

/-- **Live-set walks are exactly walks in the induced graph.**
Given an undirected simple graph $G$, a finite live set $S$, and any two live vertices $a, b$,
reachability restricted to $S$ agrees with reachability between $a, b$ in the induced graph.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (unit-induced graph); the walk correspondence is proved here. -/
theorem linked_iff_induced (G : SimpleGraph V) (s : Finset V) (a b : s) :
    Linked G s a.val b.val ↔ (G.induce (↑s : Set V)).Reachable a b := by
  constructor
  · have lift {x y : V} (p : Linked G s x y) (hx : x ∈ s) (hy : y ∈ s) :
        (G.induce (↑s : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction p with
      | refl => exact .refl _
      | tail _ step ih =>
        exact (ih step.1).trans ((show (G.induce (↑s : Set V)).Adj ⟨_, step.1⟩ ⟨_, hy⟩
          from step.2.2).reachable)
    exact fun h => lift h a.2 b.2
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | @cons x y z adj _ ih => exact ih.head ⟨x.2, y.2, adj⟩

private lemma reverse {G : SimpleGraph V} {s : Finset V} {a b : V} (h : Linked G s a b) :
    Linked G s b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head ⟨step.2.1, step.1, step.2.2.symm⟩

variable [DecidableEq V]

/-- **The unit component at the token.**
For a finite live set $S$ with natural weights $w$ on labels of a simple graph, and current
unit vertex $u$ in $S$, collect the weight-one vertices reachable from $u$ using only
weight-one live vertices. Heavy vertices cannot connect two pieces of this component.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9, p. 7 (the number $n_u$). -/
noncomputable def unitComponent (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) (u : V) :
    Finset V := by
  classical
  let t := s.filter fun x => w x = 1
  exact t.filter (Linked G t u)

-- A nonterminal move strictly reduces total live weight.
private lemma reduce_sum (s : Finset V) (w : V → ℕ) {u : V} (hu : u ∈ s) {k : ℕ} (hk : k < w u) :
    ∑ x ∈ s, Function.update w u k x < ∑ x ∈ s, w x := by
  apply sum_lt_sum _ ⟨u, hu, by simpa using hk⟩
  intro x _; by_cases h : x = u
  · simpa [h] using hk.le
  · simp [Function.update_of_ne h]

private lemma drain_sum (s : Finset V) (w : V → ℕ) {u : V} (hu : u ∈ s) (hw : 0 < w u) :
    ∑ x ∈ s.erase u, Function.update w u 0 x < ∑ x ∈ s, w x := by
  have he : ∑ x ∈ s.erase u, Function.update w u 0 x = ∑ x ∈ s.erase u, w x :=
    sum_congr rfl fun x hx => Function.update_of_ne (mem_erase.mp hx).1 ..
  rw [he, ← sum_erase_add s w hu]; omega

/-- **Winning by reducing the current heap, then moving.**
On a finite live set $S$ of an undirected graph with self loops and natural heap sizes $w$,
the player at $u\in S$ chooses a strictly smaller size. If it is positive, the token stays
or follows an edge. A reduction to zero removes $u$, shortcuts its neighbors, and sends the
token to a surviving former neighbor; draining the last vertex wins immediately. Winning
means that a legal move ends the game or leaves the opponent a nonwinning position.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §1, Definition 1 (normal-play undirected Vertex Nim). -/
def Wins (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) (u : V) : Prop :=
  ∃ _hu : u ∈ s,
    (∃ k, 0 < k ∧ ∃ _hk : k < w u, ∃ v ∈ s, (v = u ∨ G.Adj u v) ∧
      ¬ Wins G s (Function.update w u k) v) ∨
    (∃ _hp : 0 < w u, s.erase u = ∅ ∨ ∃ v ∈ s.erase u, G.Adj u v ∧
      ¬ Wins (shortcut G u) (s.erase u) (Function.update w u 0) v)
termination_by ∑ x ∈ s, w x
decreasing_by
  · exact reduce_sum s w _hu _hk
  · exact drain_sum s w _hu _hp

private abbrev Drain (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) (u : V) :=
  s.erase u = ∅ ∨ ∃ v ∈ s.erase u, G.Adj u v ∧
    ¬ Wins (shortcut G u) (s.erase u) (Function.update w u 0) v

private lemma one_move (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) {u : V} (hu : u ∈ s)
    (hw : w u = 1) : Wins G s w u ↔ Drain G s w u := by
  rw [Wins.eq_def]; constructor
  · rintro ⟨_, ⟨k, hp, hk, _⟩ | ⟨_, h⟩⟩
    · omega
    · exact h
  · exact fun h => ⟨hu, Or.inr ⟨by omega, h⟩⟩

/-- **A heavy current vertex always offers a winning move.**
On a finite undirected board with natural heaps and a loop at every live vertex, if the token
is live and its heap has at least two counters, the player to move can win. This local fact
does not require the full board to be connected.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (heavy current vertex). -/
theorem wins_of_heavy (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) {u : V}
    (hu : u ∈ s) (hw : 2 ≤ w u) : Wins G s w u := by
  rw [Wins.eq_def]; refine ⟨hu, ?_⟩
  by_cases h : Drain G s w u
  · exact Or.inr ⟨by omega, h⟩
  · refine Or.inl ⟨1, by decide, by omega, u, hu, Or.inl rfl, ?_⟩
    rw [one_move _ _ _ hu (Function.update_self ..)]
    simpa only [Drain, Function.update_idem] using h

private lemma neighbor {G : SimpleGraph V} {s : Finset V} {u z : V} (h : Linked G s u z)
    (hne : u ≠ z) : ∃ v ∈ s.erase u, G.Adj u v := by
  obtain ⟨v, ⟨_, hv, he⟩, _⟩ := h.cases_head.resolve_left hne
  exact ⟨v, mem_erase.mpr ⟨he.ne.symm, hv⟩, he⟩

private lemma shortcut_link {G : SimpleGraph V} {s : Finset V} {u v : V} (hu : u ∈ s)
    (hv : v ∈ s.erase u) (he : G.Adj u v) {z : V} (hz : z ∈ s.erase u) :
    Linked (shortcut G u) (s.erase u) v z ↔ Linked G s u z := by
  constructor
  · intro h
    have lift {a b} (p : Linked (shortcut G u) (s.erase u) a b) : Linked G s a b := by
      induction p with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨ha, hb, _, _, _, h | ⟨h1, h2⟩⟩ := step
        · exact ih.tail ⟨(mem_erase.mp ha).2, (mem_erase.mp hb).2, h⟩
        · exact (ih.tail ⟨(mem_erase.mp ha).2, hu, h1⟩).tail ⟨hu, (mem_erase.mp hb).2, h2⟩
    exact (lift h).head ⟨hu, (mem_erase.mp hv).2, he⟩
  · intro h
    let f (a : V) := if a = u then v else a
    have push {a b} (p : Linked G s a b) : Linked (shortcut G u) (s.erase u) (f a) (f b) := by
      induction p with
      | refl => exact .refl
      | @tail b c _ step ih =>
        obtain ⟨hb, hc, e⟩ := step
        by_cases eq : f b = f c
        · exact eq ▸ ih
        apply ih.tail
        have live {x} (h : x ∈ s) : f x ∈ s.erase u := by
          by_cases ex : x = u <;> simp [f, ex, hv, h]
        refine ⟨live hb, live hc, (mem_erase.mp (live hb)).1, (mem_erase.mp (live hc)).1, eq, ?_⟩
        by_cases eb : b = u
        · subst b
          have hcu := e.ne.symm
          exact Or.inr (by simpa [f, hcu] using And.intro he.symm e)
        · by_cases ec : c = u
          · subst c; exact Or.inr (by simpa [f, eb] using And.intro e he)
          · exact Or.inl (by simpa [f, eb, ec] using e)
    simpa [f, (mem_erase.mp hz).1] using push h

private abbrev Conn (G : SimpleGraph V) (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, Linked G s x y

private lemma still_connected {G : SimpleGraph V} {s : Finset V} {u : V} (hu : u ∈ s)
    (hc : Conn G s) : Conn (shortcut G u) (s.erase u) := by
  intro a ha b hb
  obtain ⟨v, hv, he⟩ := neighbor (hc u hu a (mem_erase.mp ha).2) (mem_erase.mp ha).1.symm
  have va := (shortcut_link hu hv he ha).mpr (hc _ hu _ (mem_erase.mp ha).2)
  have vb := (shortcut_link hu hv he hb).mpr (hc _ hu _ (mem_erase.mp hb).2)
  exact (reverse va).trans vb

/-- **Draining a unit vertex removes exactly one member of its unit component.**
For a finite live board in an undirected fully looped graph with natural heaps, let $u$ be the
live unit vertex being drained and $v$ a distinct live neighbor of weight one. After the move
to $v$ and the shortcut operation, its unit component is the old component of $u$ minus $u$. No
connectivity of the ambient graph is needed for this local statement.

Source: Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (unit-component induction); the set equality is proved here. -/
theorem unit_shrink {G : SimpleGraph V} {s : Finset V} {w : V → ℕ} {u v : V}
    (hu : u ∈ s) (hwu : w u = 1) (hv : v ∈ s.erase u) (hwv : w v = 1) (adj : G.Adj u v) :
    unitComponent (shortcut G u) (s.erase u) (Function.update w u 0) v =
      (unitComponent G s w u).erase u := by
  classical
  let A := s.filter fun x => w x = 1
  have eq : (s.erase u).filter (fun x => Function.update w u 0 x = 1) = A.erase u := by
    ext x; by_cases e : x = u <;> simp [e, A, Function.update_of_ne]
  have hU : u ∈ A := mem_filter.mpr ⟨hu, hwu⟩
  have hV : v ∈ A.erase u := mem_erase.mpr
    ⟨(mem_erase.mp hv).1, mem_filter.mpr ⟨(mem_erase.mp hv).2, hwv⟩⟩
  unfold unitComponent; rw [eq]
  change (A.erase u).filter (Linked (shortcut G u) (A.erase u) v) =
    (A.filter (Linked G A u)).erase u
  ext z
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hn, hs⟩, hl⟩
    exact ⟨hn, hs, (shortcut_link hU hV adj (mem_erase.mpr ⟨hn, hs⟩)).mp hl⟩
  · rintro ⟨hn, hs, hl⟩
    exact ⟨⟨hn, hs⟩, (shortcut_link hU hV adj (mem_erase.mpr ⟨hn, hs⟩)).mpr hl⟩

private theorem uniform (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) (u : V)
    (hc : Conn G s) (hu : u ∈ s) (hall : ∀ x ∈ s, w x = 1) : Wins G s w u ↔ s.card % 2 = 1 := by
  rw [one_move G s w hu (hall u hu)]
  have hcard := card_erase_add_one hu
  by_cases hz : s.erase u = ∅
  · rw [hz, card_empty] at hcard
    exact iff_of_true (Or.inl hz) (by omega)
  · have after (v : V) (hv : v ∈ s.erase u) :
        Wins (shortcut G u) (s.erase u) (Function.update w u 0) v ↔ (s.erase u).card % 2 = 1 := by
      apply uniform _ _ _ v (still_connected hu hc) hv
      intro x hx
      rw [Function.update_of_ne (mem_erase.mp hx).1, hall x (mem_erase.mp hx).2]
    constructor
    · rintro (e | ⟨v, hv, _, h⟩)
      · exact (hz e).elim
      · rw [after v hv] at h; omega
    · intro ho
      obtain ⟨z, hz'⟩ := nonempty_iff_ne_empty.mpr hz
      obtain ⟨v, hv, adj⟩ := neighbor (hc u hu z (mem_erase.mp hz').2) (mem_erase.mp hz').1.symm
      exact Or.inr ⟨v, hv, adj, fun h => by have := (after v hv).mp h; omega⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hu

private theorem mixed_one (G : SimpleGraph V) (s : Finset V) (w : V → ℕ) (u : V)
    (hu : u ∈ s) (hw : w u = 1) (hp : ∀ x ∈ s, 0 < w x) (hbig : ∃ y ∈ s, 2 ≤ w y) :
    Wins G s w u ↔ (unitComponent G s w u).card % 2 = 0 := by
  classical
  rw [one_move G s w hu hw]
  let C := unitComponent G s w u
  have hU : u ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨hu, hw⟩, ReflTransGen.refl⟩
  obtain ⟨b, hb, hbw⟩ := hbig
  have hbu : b ≠ u := fun e => by subst b; omega
  have hB := mem_erase.mpr ⟨hbu, hb⟩
  have hnon := ne_empty_of_mem hB
  have wB : 2 ≤ Function.update w u 0 b := by simpa only [Function.update_of_ne hbu] using hbw
  have after (v : V) (hv : v ∈ s.erase u) (adj : G.Adj u v) :
      ¬ Wins (shortcut G u) (s.erase u) (Function.update w u 0) v ↔ w v = 1 ∧ C.card % 2 = 0 := by
    have he : Function.update w u 0 v = w v := Function.update_of_ne (mem_erase.mp hv).1 ..
    by_cases hv1 : w v = 1
    · have sub := mixed_one (shortcut G u) (s.erase u) (Function.update w u 0) v hv (he.trans hv1)
          (fun x hx => by simpa only [Function.update_of_ne (mem_erase.mp hx).1] using
                            hp x (mem_erase.mp hx).2) ⟨b, hB, wB⟩
      rw [sub, unit_shrink hu hw hv hv1 adj]
      change ¬ (C.erase u).card % 2 = 0 ↔ _
      have hc := card_erase_add_one hU; omega
    · have hpos := hp v (mem_erase.mp hv).2
      exact iff_of_false (not_not.mpr (wins_of_heavy _ _ _ hv (by omega))) (fun h => hv1 h.1)
  constructor
  · rintro (e | ⟨v, hv, adj, h⟩)
    · exact (hnon e).elim
    · exact ((after v hv adj).mp h).2
  · intro parity
    have hpos := card_pos.mpr ⟨u, hU⟩
    change C.card % 2 = 0 at parity
    obtain ⟨z, hz, hne⟩ := C.exists_mem_ne (by omega) u
    have path : Linked G (s.filter fun x => w x = 1) u z := (mem_filter.mp hz).2
    obtain ⟨v, hv, adj⟩ := neighbor path hne.symm
    obtain ⟨hvu, hvm⟩ := mem_erase.mp hv
    obtain ⟨hvs, hv1⟩ := mem_filter.mp hvm
    have hstay := mem_erase.mpr ⟨hvu, hvs⟩
    exact Or.inr ⟨v, hstay, adj, (after v hstay adj).mpr ⟨hv1, parity⟩⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hu

/-- **Outcome classification for finite connected fully looped Vertex Nim.**
On a nonempty finite connected undirected graph, give each vertex a loop and a positive integer
heap and choose any starting vertex $u$. If every heap is one, the next player wins exactly
when the full vertex count is odd. Otherwise a current heap of at least two wins; a current
heap of one wins exactly when its component in the subgraph induced by the unit heaps has even
size. The moves reduce before moving, with clique shortcuts on deletion and last move winning.

Source: Eric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), v1, August 3, 2012, §4, Proposition 9, p. 7 (classification in the proof, not the algorithmic running-time bound). -/
theorem outcome [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (w : V → ℕ)
    (hp : ∀ x, 0 < w x) (u : V) : Wins G univ w u ↔
      if ∀ x, w x = 1 then Odd (Fintype.card V)
      else 2 ≤ w u ∨ w u = 1 ∧ Even (unitComponent G univ w u).card := by
  split_ifs with hall
  · rw [Nat.odd_iff, ← card_univ]
    apply uniform _ _ _ _ _ (mem_univ _) (fun x _ => hall x)
    intro a _ b _
    have h := (G.reachable_iff_reflTransGen _ _).mp (hc.preconnected a b)
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact (ih (mem_univ _)).tail ⟨mem_univ _, mem_univ _, e⟩
  · push Not at hall
    obtain ⟨b, hb⟩ := hall
    by_cases h : w u = 1
    · have hbw := hp b
      have h' := mixed_one G univ w u (mem_univ _) h (fun x _ => hp x) ⟨b, mem_univ _, by omega⟩
      simpa [h, Nat.even_iff] using h'
    · have hu := hp u
      exact iff_of_true (wins_of_heavy G _ w (mem_univ u) (by omega)) (Or.inl (by omega))

end MathlibExt.GameTheory.LoopedVertexNim
