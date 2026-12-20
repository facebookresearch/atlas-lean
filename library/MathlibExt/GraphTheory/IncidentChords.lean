/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cycles with many chords at one vertex (Erdős Problem 767)

Erdős Problem 767: let `g_k(n)` be the maximal number of edges of a graph on `n` vertices that does
not contain a cycle with `k` chords incident to a vertex on the cycle. Is `g_k(n) = (k + 1) n - (k +
1)²` for `n` sufficiently large?
-/

module

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

namespace MathlibExt.GraphTheory.CycleIncidentChordsErdosProblem767Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #767, https://www.erdosproblems.com/767 (status
PROVED). UnsolvedMath record UM-30007024 (`EP-767`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A chord of a cycle at a cycle vertex `v` is an edge `v w` of the graph with `w` on the cycle that is
not an edge of the cycle; the cycle has `k` chords at `v` when `k` distinct such `w` exist
(containing a cycle with at least `k` chords at a vertex). `g_k(n) = (k + 1) n - (k + 1)²` is stated
as an upper bound for all such graphs on `Fin n` and attainment by one of them, for `k ≥ 1` and all
large `n`. For `K_{k + 1, n-k-1}`, `completeBipartiteGraph_avoids_incidentChords` gives the
avoidance and `Extremal.cut_edges` gives the edge count.
Compared with the formal-conjectures statement
`ErdosProblems/767.lean` (formal-conjectures states Jiang's explicit range `n ≥ 3k + 3`; this module
states the problem's 'n sufficiently large'; no code imported).
-/

/-- `G` contains a cycle through a vertex `v` together with `k` distinct chords of the cycle at `v`:
edges `v w` of `G` with `w` on the cycle that are not edges of the cycle. -/
def HasCycleWithIncidentChords {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ S : Finset V, S.card = k ∧
    ∀ w ∈ S, G.Adj v w ∧ w ∈ c.support ∧ s(v, w) ∉ c.edges

/-- Erdős Problem 767: for every `k ≥ 1` and all large `n`, the largest number of edges of a graph
on `n` vertices with no cycle having `k` chords at one of its vertices is `(k + 1) n - (k + 1)²`. -/
def incidentChordsExtremalNumber : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
    (∀ G : SimpleGraph (Fin n), ¬ HasCycleWithIncidentChords G k →
      G.edgeSet.ncard ≤ (k + 1) * n - (k + 1) ^ 2) ∧
    ∃ G : SimpleGraph (Fin n), ¬ HasCycleWithIncidentChords G k ∧
      G.edgeSet.ncard = (k + 1) * n - (k + 1) ^ 2


/-!
The proof below gives the eventual formula without needing the sharper threshold `3k + 3`.
Write `h = k + 1`. An outside vertex has at most `h` neighbors on a path, since any more
would close a cycle with `k` incident chords. Start depth-first exploration with a prescribed
path: the global edge deficit bounds that path's deficit. In a counterexample this bounds the
lengths of cycles and then of paths, by shortcutting a path past all but its last neighbor.
Low-degree deletion leaves a bounded seed from which the graph grows by adding vertices with
`h` earlier neighbors. The absence of a cycle on `2h` vertices bounds common neighborhoods
and hence the size of every growth round. This bounds the order of all counterexamples.
The matching construction is the complete bipartite graph with one side of size `h`.
-/

namespace Extremal
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]


private def nbr (s : Finset V) (v : V) := s.filter (G.Adj v)
private abbrev degOn (s : Finset V) (v : V) := (nbr G s v).card
private def mass (s : Finset V) := ∑ v ∈ s, degOn G s v

omit [DecidableEq V] in
private lemma mass_univ : mass G univ = 2 * G.edgeSet.ncard := by
  classical
  have eqn (v : V) : nbr G univ v = G.neighborFinset v := by ext; simp [nbr]
  simp only [mass, degOn, eqn, SimpleGraph.card_neighborFinset_eq_degree,
    G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma deg_mono {s t : Finset V} (st : s ⊆ t) (v : V) : degOn G s v ≤ degOn G t v :=
  card_le_card (filter_subset_filter _ st)

omit [Fintype V] in
private lemma deg_insert {s : Finset V} {x : V} (off : x ∉ s) (y : V) :
    degOn G (insert x s) y = degOn G s y + if G.Adj y x then 1 else 0 := by
  simp only [degOn, nbr, filter_insert]; split <;> simp [off]

omit [Fintype V] in
private lemma mass_insert {s : Finset V} {x : V} (off : x ∉ s) :
    mass G (insert x s) = mass G s + 2 * degOn G s x := by
  rw [mass, sum_insert off]; simp only [deg_insert G off, G.loopless.irrefl, ite_false, add_zero,
    sum_add_distrib]
  have eqn : (∑ y ∈ s, if G.Adj y x then 1 else 0) = degOn G s x := by
    rw [sum_boole]; apply congrArg Finset.card; ext y; simp [nbr, G.adj_comm]
  rw [eqn]; unfold mass; omega

omit [Fintype V] in
private lemma rim {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    let R := (c.finite_neighborSet_toSubgraph (w := v)).toFinset
    R.card = 2 ∧ R ⊆ nbr G c.support.toFinset v ∧ (∀ x, x ∈ R ↔ s(v, x) ∈ c.edges) := by
  classical
  refine ⟨(Set.ncard_eq_toFinset_card _ (c.finite_neighborSet_toSubgraph (w := v))).symm.trans
    (hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support), ?_, ?_⟩
  · intro x hx; have ha : c.toSubgraph.Adj v x := (Set.Finite.mem_toFinset _).mp hx
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph ha.symm),
      c.toSubgraph.adj_sub ha⟩
  · intro x; simp only [Set.Finite.mem_toFinset, Subgraph.mem_neighborSet,
      Walk.adj_toSubgraph_iff_mem_edges]

omit [Fintype V] in
private lemma cycle_bound {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k)
    {v u : V} (c : G.Walk v v) (hc : c.IsCycle) (hu : u ∈ c.support) :
    degOn G c.support.toFinset u ≤ k + 1 := by
  classical
  let q := c.rotate u hu
  have hq : q.IsCycle := (Walk.isCycle_rotate hu).mpr hc
  let R := (q.finite_neighborSet_toSubgraph (w := u)).toFinset
  have ⟨two, sub, edges⟩ := rim G q hq
  have same : q.support.toFinset = c.support.toFinset := by
    ext j; simp only [List.mem_toFinset, q, Walk.mem_support_rotate_iff]
  by_contra! many
  have size : k ≤ ((nbr G q.support.toFinset u) \ R).card := by
    rw [card_sdiff_of_subset sub, two, same]; change _ < (nbr G _ _).card at many; omega
  obtain ⟨S, hs, card⟩ := exists_subset_card_eq size
  apply free; refine ⟨u, q, hq, S, card, ?_⟩
  intro x hx; obtain ⟨h, notrim⟩ := mem_sdiff.mp (hs hx); obtain ⟨mem, ha⟩ := mem_filter.mp h
  exact ⟨ha, List.mem_toFinset.mp mem, fun e => notrim ((edges x).mpr e)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma close_path (l : List V) (hl : l.Nodup) (hc : l.IsChain G.Adj) (len : 3 ≤ l.length)
    (hn : l ≠ []) (edge : G.Adj (l.getLast hn) (l.head hn)) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ ∀ u, u ∈ c.support ↔ u ∈ l := by
  let p := Walk.ofSupport l hn hc
  let c := p.concat edge
  have hp : p.IsPath := Walk.IsPath.mk' (by simpa [p] using hl)
  have length : 3 ≤ c.length := by simp [c, p, Walk.length_ofSupport]; omega
  refine ⟨_, c, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨by simpa [c, Walk.dropLast_concat] using hp, length⟩, ?_⟩
  intro x; simp only [c, Walk.support_concat, p, Walk.support_ofSupport, List.mem_append,
    List.mem_singleton]; exact or_iff_left_of_imp fun eq => eq ▸ List.head_mem hn

-- Any path avoiding v contains at most k + 1 neighbors of v: trim to the first and last
-- neighbors and close through v. Only two of the incident edges of that cycle are rim edges.
omit [Fintype V] in
private lemma path_bound {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k)
    (l : List V) (nd : l.Nodup) (ch : l.IsChain G.Adj) (v : V) (off : v ∉ l) :
    degOn G l.toFinset v ≤ k + 1 := by
  classical
  generalize hlen : l.length = N
  induction N using Nat.strong_induction_on generalizing l with
  | ind N ih =>
    cases l with
    | nil => simp [degOn, nbr]
    | cons a t =>
      have oa : a ∉ t := (List.nodup_cons.mp nd).1
      by_cases ha : G.Adj v a
      · by_cases nil : t = []
        · subst t; exact (card_le_card (filter_subset _ _)).trans (by simp)
        let b := t.getLast nil
        let q := t.dropLast
        have ht : q ++ [b] = t := List.dropLast_append_getLast nil
        have orig : a :: t = (a :: q) ++ [b] := by simp [ht]
        by_cases hb : G.Adj v b
        · have pth : (v :: a :: t).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨ha, ch⟩
          have last : (v :: a :: t).getLast (by simp) = b := by rw [← ht]; simp
          have close : G.Adj ((v :: a :: t).getLast (by simp)) v := last ▸ hb.symm
          obtain ⟨_, c, hcy, mem⟩ := close_path G (v :: a :: t) (List.nodup_cons.mpr ⟨off, nd⟩)
            pth (by have := List.length_pos_iff.mpr nil; simp; omega) (by simp) close
          have cb := cycle_bound G free c hcy ((mem v).mpr (by simp))
          exact (deg_mono G (fun x hx => List.mem_toFinset.mpr ((mem x).mpr
            (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx)))) v).trans cb
        · rw [orig] at nd ch off ⊢
          have h := ih (a :: q).length (by rw [← hlen, orig]; simp)
            (a :: q) nd.of_append_left ch.left_of_append
            (fun e => off (List.mem_append_left _ e)) rfl
          simpa [degOn, nbr, filter_insert, hb, ha] using h
      · have h := ih t.length (by simp only [List.length_cons] at hlen; omega) t
          (List.nodup_cons.mp nd).2 ch.of_cons
          (fun e => off (List.mem_cons_of_mem _ e)) rfl
        simpa [degOn, nbr, filter_insert, ha] using h

private def links (A U : Finset V) := ∑ v ∈ U, degOn G A v

omit [Fintype V] in
private lemma links_insert {A : Finset V} (U : Finset V) {x : V} (off : x ∉ A) :
    links G (insert x A) U = links G A U + degOn G U x := by
  simp only [links, deg_insert G off, sum_add_distrib, sum_boole]
  congr 1; apply congrArg Finset.card; ext j; simp [nbr, G.adj_comm]

omit [Fintype V] [DecidableEq V] in
private lemma links_symm (A U : Finset V) : links G A U = links G U A := by
  classical
  simp only [links, degOn, nbr, card_filter]; rw [sum_comm]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _
  simp only [G.adj_comm (u := u) (v := v)]

omit [Fintype V] in
private lemma mass_union {A U : Finset V} (dis : Disjoint A U) :
    mass G (A ∪ U) = mass G A + mass G U + 2 * links G A U := by
  have d (v : V) : degOn G (A ∪ U) v = degOn G A v + degOn G U v := by
    simp only [degOn, nbr, filter_union]
    exact card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))
  simp only [mass, sum_union dis, d, sum_add_distrib]
  have := links_symm G A U; unfold links at this; unfold links; omega

-- Start depth-first exploration with a prescribed path as the stack. Pushing a
-- vertex costs at most h edges to earlier vertices; a stack vertex with no edge
-- to an unexplored vertex may simply be popped.
omit [Fintype V] in
private lemma anchored {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k)
    (U : Finset V) (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj)
    (dis : ∀ v ∈ U, v ∉ p) :
    mass G U + 2 * links G p.toFinset U ≤ 2 * (k + 1) * U.card := by
  classical
  induction U using Finset.strongInductionOn generalizing p with
  | _ U ih =>
    have push (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj) (dis : ∀ v ∈ U, v ∉ p)
        (x : V) (hx : x ∈ U) (join : (x :: p).IsChain G.Adj) :
        mass G U + 2 * links G p.toFinset U ≤ 2 * (k + 1) * U.card := by
      have off := dis x hx
      have h := ih (U.erase x) (erase_ssubset hx) (x :: p) (List.nodup_cons.mpr ⟨off, nd⟩) join
        (fun v hv => by
          simp only [List.mem_cons, not_or]
          exact ⟨(mem_erase.mp hv).1, dis _ (mem_of_mem_erase hv)⟩)
      rw [List.toFinset_cons, links_insert G _ (by simpa using off), card_erase_of_mem hx] at h
      have hm := mass_insert G (s := U.erase x) (x := x) (by simp)
      rw [insert_erase hx] at hm
      have hl : links G p.toFinset U = degOn G p.toFinset x + links G p.toFinset (U.erase x) := by
        unfold links; rw [← sum_erase_add _ _ hx, add_comm]
      have hd := path_bound G free p nd ch x off
      have hc : U.card = (U.card - 1) + 1 := by have := card_pos.mpr ⟨x, hx⟩; omega
      have prod := congrArg (fun t => 2 * (k + 1) * t) hc
      change 2 * (k + 1) * U.card = 2 * (k + 1) * (U.card - 1 + 1) at prod
      nlinarith only [h, hm, hl, hd, prod]
    induction p with
    | nil =>
      rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [mass, links]
      · exact push [] nd ch dis x hx (List.isChain_singleton _)
    | cons v p ihp =>
      by_cases has : ∃ x ∈ U, G.Adj x v
      · obtain ⟨x, hx, ha⟩ := has
        exact push _ nd ch dis x hx (List.isChain_cons_cons.mpr ⟨ha, ch⟩)
      · have no : degOn G U v = 0 := by
          apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
          intro x hx; obtain ⟨hx, ha⟩ := mem_filter.mp hx; exact has ⟨x, hx, ha.symm⟩
        rw [List.toFinset_cons, links_insert G _ (by simpa using (List.nodup_cons.mp nd).1),
          no, add_zero]
        exact ihp (List.nodup_cons.mp nd).2 ch.of_cons
          (fun x hx h => dis _ hx (List.mem_cons_of_mem _ h))

private def Dense (h : ℕ) := h * Fintype.card V < G.edgeSet.ncard + h ^ 2

private lemma path_density {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj) :
    2 * (k + 1) * p.length < mass G p.toFinset + 2 * (k + 1) ^ 2 := by
  classical
  let S := p.toFinset
  have bound := anchored G free Sᶜ p nd ch (fun x hx => by simpa [S] using hx)
  have eqn := mass_union G (disjoint_compl_right (a := S))
  rw [sup_compl_eq_top, Finset.top_eq_univ, mass_univ] at eqn
  have sizes : Sᶜ.card + p.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nd]; exact card_compl_add_card _
  unfold Dense at dense
  change 2 * G.edgeSet.ncard = mass G S + mass G Sᶜ + 2 * links G S Sᶜ at eqn
  change mass G Sᶜ + 2 * links G S Sᶜ ≤ _ at bound
  change _ < mass G S + _
  rw [← sizes] at dense; nlinarith only [dense, eqn, bound]

-- In a counterexample every cycle has fewer than 2h vertices: the degrees within
-- its vertex set are at most h, whereas the path-stack estimate forces more edges.
omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma ring_short {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) (l : List V) (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (hn : l ≠ []) (edge : G.Adj (l.getLast hn) (l.head hn)) : l.length < 2 * (k + 1) := by
  classical
  by_cases len : 3 ≤ l.length
  · obtain ⟨v, c, hc, mem⟩ := close_path G l nd ch len hn edge
    have eqn : c.support.toFinset = l.toFinset := by ext j; simpa using mem j
    have bound : mass G l.toFinset ≤ l.length * (k + 1) := calc
      _ ≤ ∑ _ ∈ l.toFinset, (k + 1) := by
        apply sum_le_sum; intro j hj
        rw [← eqn]; exact cycle_bound G free c hc ((mem j).mpr (List.mem_toFinset.mp hj))
      _ = _ := by simp [List.toFinset_card_of_nodup nd]
    have density := path_density G free dense l nd ch
    by_contra! big
    nlinarith [Nat.mul_le_mul_left (k + 1) big]
  · omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma last_neighbor (a : V) (l : List V) (has : ∃ b ∈ l, G.Adj a b) :
    ∃ pre b post, l = pre ++ b :: post ∧ G.Adj a b ∧ ∀ x ∈ post, ¬ G.Adj a x := by
  classical
  induction l with
  | nil => simp at has
  | cons x l ih =>
    by_cases hit : ∃ b ∈ l, G.Adj a b
    · obtain ⟨p, b, q, rfl, e, h⟩ := ih hit; exact ⟨x :: p, b, q, rfl, e, h⟩
    · obtain ⟨b, hb, e⟩ := has
      have bx : b = x := (List.mem_cons.mp hb).resolve_right (fun h => hit ⟨_, h, e⟩)
      exact ⟨[], x, l, rfl, bx ▸ e, fun y hy ey => hit ⟨y, hy, ey⟩⟩

-- Jump to the last neighbor of the current vertex on the path. No jump spans a
-- long segment (it would close a long cycle); the resulting shortcut path has
-- only its consecutive edges. Keep its edge count rather than a chordlessness API.
private lemma shortcut {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) (a : V) (l : List V) (nd : (a :: l).Nodup)
    (ch : (a :: l).IsChain G.Adj) :
    ∃ q : List V, q ⊆ l ∧ (a :: q).Nodup ∧ (a :: q).IsChain G.Adj ∧
      mass G (a :: q).toFinset ≤ 2 * (a :: q).length ∧
      (a :: l).length ≤ 2 * (k + 1) * (a :: q).length := by
  generalize hl : l.length = N
  induction N using Nat.strong_induction_on generalizing a l with
  | ind N ih =>
    cases l with
    | nil =>
      exact ⟨[], by simp, nd, ch, by simp [mass, degOn, nbr, filter_singleton], by simp; omega⟩
    | cons b t =>
      obtain ⟨u, y, v, split, adj, away⟩ := last_neighbor G a (b :: t)
        ⟨b, by simp, (List.isChain_cons_cons.mp ch).1⟩
      have rep : a :: b :: t = (a :: u) ++ (y :: v) := by rw [split]; rfl
      have seg : a :: b :: t = ((a :: u) ++ [y]) ++ v := by simp [rep]
      have short := ring_short G hk free dense ((a :: u)++[y])
        (seg ▸ nd).of_append_left (seg ▸ ch).left_of_append (by simp)
        (by simpa using adj.symm)
      obtain ⟨q, sub, hnd, hch, hm, hlength⟩ := ih v.length (by rw [← hl, split]; simp; omega)
        y v (rep ▸ nd).of_append_right (rep ▸ ch).right_of_append rfl
      have sub' : y :: q ⊆ b :: t := by
        rw [split]; exact fun _ h => List.mem_append_right u ((List.cons_subset_cons y sub) h)
      have off := (List.nodup_cons.mp nd).1
      have off' : a ∉ y :: q := fun e => off (sub' e)
      have one : nbr G (y :: q).toFinset a ⊆ {y} := by
        intro j hj; obtain ⟨inQ, edge⟩ := mem_filter.mp hj
        exact mem_singleton.mpr ((List.mem_cons.mp (List.mem_toFinset.mp inQ)).resolve_right
          (fun h => away j (sub h) edge))
      refine ⟨y :: q, sub', List.nodup_cons.mpr ⟨off', hnd⟩,
        List.isChain_cons_cons.mpr ⟨adj, hch⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, mass_insert G (by simpa using off')]
        have bound : degOn G (y :: q).toFinset a ≤ 1 := (card_le_card one).trans (by simp)
        simp only [List.length_cons] at *; omega
      · rw [rep]; simp only [List.length_append, List.length_cons] at *
        nlinarith only [hlength, short]

private def heightBound (h : ℕ) := 4 * h ^ 3

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma height {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) (l : List V) (nd : l.Nodup) (ch : l.IsChain G.Adj) :
    l.length ≤ heightBound (k + 1) := by
  classical
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l =>
    obtain ⟨q, _, nd, ch, mass, short⟩ := shortcut G hk free dense a l nd ch
    have density := path_density G free dense (a :: q) nd ch
    have small : (a :: q).length ≤ 2 * (k + 1) ^ 2 := by
      nlinarith [Nat.mul_le_mul_right (a :: q).length hk]
    unfold heightBound; exact short.trans (by nlinarith [Nat.mul_le_mul_left (2 * (k + 1)) small])

-- A longest path in any nonempty vertex set has a low-degree endpoint. Grow one
-- endpoint only; the complement strictly shrinks at each extension.
omit [Fintype V] [DecidableEq V] in
private lemma low_degree {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k) (U : Finset V)
    (hne : U.Nonempty) : ∃ v ∈ U, degOn G U v ≤ k + 1 := by
  classical
  have grow (a : V) (p : List V) (nd : (a :: p).Nodup) (ch : (a :: p).IsChain G.Adj)
      (inside : (a :: p).toFinset ⊆ U) : ∃ v ∈ U, degOn G U v ≤ k + 1 := by
    generalize eqn : U.card - (a :: p).length = N
    induction N using Nat.strong_induction_on generalizing a p with
    | ind N ih =>
      by_cases hit : ∃ x ∈ U, x ∉ a :: p ∧ G.Adj x a
      · obtain ⟨x, hx, out, e⟩ := hit
        have ins : (x :: a :: p).toFinset ⊆ U := by
          rw [List.toFinset_cons]; exact insert_subset hx inside
        have hnd := List.nodup_cons.mpr ⟨out, nd⟩
        have size := card_le_card ins; rw [List.toFinset_card_of_nodup hnd] at size
        apply ih _ _ x (a :: p) hnd (List.isChain_cons_cons.mpr ⟨e, ch⟩) ins rfl
        simp only [List.length_cons] at *; omega
      · refine ⟨a, inside (by simp), (card_le_card ?_).trans (path_bound G free p
            (List.nodup_cons.mp nd).2 ch.of_cons a (List.nodup_cons.mp nd).1)⟩
        intro x hx; obtain ⟨mem, e⟩ := mem_filter.mp hx
        have on : x ∈ a :: p := by by_contra off; exact hit ⟨x, mem, off, e.symm⟩
        exact mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((List.mem_cons.mp on).resolve_left e.ne.symm), e⟩
  obtain ⟨a, ha⟩ := hne; exact grow a [] (by simp) (by simp) (by simpa using ha)

private def Closed (h : ℕ) (A : Finset V) : Prop := ∀ v, h ≤ degOn G A v → v ∈ A

-- Delete a low-degree vertex. Exactly h earlier neighbors recover the vertex for
-- free; if it has fewer, put it in the seed and charge it to the edge deficit.
omit [Fintype V] [DecidableEq V] in
private lemma seed_exists {k : ℕ} (free : ¬ HasCycleWithIncidentChords G k) (U : Finset V) :
    ∃ S ⊆ U, mass G U + 2 * S.card ≤ 2 * (k + 1) * U.card ∧
      ∀ A, Closed G (k + 1) A → S ⊆ A → U ⊆ A := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨∅, empty_subset _, by simp [mass], fun _ _ _ => empty_subset _⟩
    obtain ⟨v, hv, degree⟩ := low_degree G free U nonempty
    let Q := U.erase v
    have off : v ∉ Q := by simp [Q]
    have back : insert v Q = U := insert_erase hv
    obtain ⟨S, sub, sz, fill⟩ := ih Q (erase_ssubset hv)
    have md := mass_insert G off; rw [back] at md
    have card : U.card = Q.card + 1 := back ▸ card_insert_of_notMem off
    have d : degOn G Q v ≤ k + 1 := (deg_mono G (erase_subset ..) v).trans degree
    by_cases full : degOn G Q v = k + 1
    · refine ⟨S, Finset.Subset.trans sub (erase_subset ..),
        by nlinarith only [md, sz, full, card], ?_⟩
      intro A closed sa; have q := fill A closed sa
      rw [← back]; exact insert_subset (closed v (full ▸ deg_mono G q v)) q
    · refine ⟨insert v S, insert_subset hv (Finset.Subset.trans sub (erase_subset ..)), ?_, ?_⟩
      · rw [card_insert_of_notMem (fun e => off (sub e))]
        nlinarith only [md, sz, d, card, Nat.lt_of_le_of_ne d full]
      · intro A closed sa; rw [← back]
        exact insert_subset (sa (mem_insert_self ..))
          (fill A closed (fun x hx => sa (mem_insert_of_mem hx)))

private def common (A : Finset V) : Finset V := univ.filter fun v => ∀ x ∈ A, G.Adj x v

-- A complete bipartite K_{h, h} has a cycle of order 2h. Bound the common
-- neighborhood of every h - set by explicitly interleaving its two parts.
private lemma common_small {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) {S : Finset V} (hs : S.card = k + 1) : (common G S).card < k + 1 := by
  classical
  by_contra! big
  obtain ⟨T, sub, ht⟩ := exists_subset_card_eq big
  let h := k + 1
  let a := (Finset.equivFinOfCardEq hs).symm
  let b := (Finset.equivFinOfCardEq ht).symm
  have cross (i j : Fin h) : G.Adj (a i).val (b j).val :=
    (mem_filter.mp (sub (b j).prop)).2 _ (a i).prop
  let f (j : Fin (2 * h)) : V :=
    let q : Fin h := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then (a q).val else (b q).val
  have inj : Function.Injective f := by
    intro i j eqn; dsimp only [f] at eqn
    split at eqn <;> split at eqn <;> rename_i hi hj
    · have t := a.injective (Subtype.ext eqn)
      have val : i.val / 2 = j.val / 2 := congrArg Fin.val t
      apply Fin.ext; omega
    · exact ((cross _ _).ne eqn).elim
    · exact ((cross _ _).ne eqn.symm).elim
    · have t := b.injective (Subtype.ext eqn)
      have val : i.val / 2 = j.val / 2 := congrArg Fin.val t
      apply Fin.ext; omega
  have step (i j : Fin (2 * h)) (opp : i.val % 2 ≠ j.val % 2) : G.Adj (f i) (f j) := by
    dsimp only [f]; split <;> split <;> first | exact cross _ _ | exact (cross _ _).symm | omega
  let l := List.ofFn f
  have ch : l.IsChain G.Adj := by
    apply List.isChain_iff_getElem.mpr; intro i hi
    simp only [l, List.length_ofFn] at hi; simp only [l, List.getElem_ofFn]; apply step
    change i % 2 ≠ (i + 1) % 2; omega
  have hn : l ≠ [] := by intro z; have := congrArg List.length z; simp [l, h] at this
  have close : G.Adj (l.getLast hn) (l.head hn) := by
    simp only [l, List.getLast_ofFn, List.head_ofFn]; apply step; dsimp [h]; omega
  have impossible := ring_short G hk free dense l (List.nodup_ofFn.mpr inj) ch hn close
  simp only [l, List.length_ofFn, h] at impossible; omega

private def expand (h : ℕ) (A : Finset V) := A ∪ univ.filter fun v => h ≤ degOn G A v

private lemma expand_card {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) (A : Finset V) :
    (expand G (k + 1) A).card ≤ A.card + (k + 1) * 2 ^ A.card := by
  classical
  let fam := A.powersetCard (k + 1)
  have cover : (univ.filter fun v => k + 1 ≤ degOn G A v) ⊆ fam.biUnion (common G) := by
    intro x hx; obtain ⟨S, sub, sz⟩ := exists_subset_card_eq (mem_filter.mp hx).2
    have sa : S ⊆ A := fun v hv => (mem_filter.mp (sub hv)).1
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨sa, sz⟩, mem_filter.mpr
      ⟨mem_univ _, fun v hv => (mem_filter.mp (sub hv)).2.symm⟩⟩
  have bound : (fam.biUnion (common G)).card ≤ (k + 1) * 2 ^ A.card := calc
    _ ≤ ∑ S ∈ fam, (common G S).card := card_biUnion_le
    _ ≤ ∑ _ ∈ fam, (k + 1) := sum_le_sum fun S hS =>
      (common_small G hk free dense (mem_powersetCard.mp hS).2).le
    _ = (k + 1) * fam.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [← card_powerset]; apply card_le_card
      intro T hT; exact mem_powerset.mpr (mem_powersetCard.mp hT).1)
  exact (card_union_le ..).trans (Nat.add_le_add_left ((card_le_card cover).trans bound) _)

private def layer (h : ℕ) (s : Finset V) : ℕ → Finset V
  | 0 => s
  | j + 1 => expand G h (layer h s j)

private lemma layer_inc (h : ℕ) (s : Finset V) (j : ℕ) : layer G h s j ⊆ layer G h s (j + 1) :=
  subset_union_left

-- A newly infected vertex must have a neighbor first infected in the previous
-- round. Following these witnesses back, strictly decreasing times give a path.
private lemma layer_path (h : ℕ) (S : Finset V) (t : ℕ) (v : V)
    (hv : v ∈ layer G h S (t + 1)) (out : v ∉ layer G h S t) :
    ∃ p : List V, (v :: p).Nodup ∧ (v :: p).IsChain G.Adj ∧ p.length = t ∧
      (v :: p).toFinset ⊆ layer G h S (t + 1) := by
  induction t generalizing v with
  | zero => exact ⟨[], by simp, by simp, rfl, by simpa using hv⟩
  | succ t ih =>
    let A := layer G h S t
    let B := layer G h S (t + 1)
    have count : h ≤ degOn G B v := (mem_filter.mp ((mem_union.mp hv).resolve_left out)).2
    have prev : ∃ u ∈ B, u ∉ A ∧ G.Adj v u := by
      by_contra! none
      have sub : nbr G B v ⊆ nbr G A v := by
        intro u hu; obtain ⟨mem, adj⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨by by_contra no; exact none u mem no adj, adj⟩
      exact out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, count.trans (card_le_card sub)⟩))
    obtain ⟨u, mem, nu, edge⟩ := prev
    obtain ⟨p, nd, ch, len, sub⟩ := ih u mem nu
    refine ⟨u :: p, List.nodup_cons.mpr ⟨fun h => out (sub (List.mem_toFinset.mpr h)), nd⟩,
      List.isChain_cons_cons.mpr ⟨edge, ch⟩, by simp [len], ?_⟩
    rw [List.toFinset_cons]; exact insert_subset hv (sub.trans (layer_inc G h S (t + 1)))

private def population (h : ℕ) : ℕ → ℕ
  | 0 => h ^ 2
  | t + 1 => population h t + h * 2 ^ (population h t)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma order_bound {k : ℕ} (hk : 1 ≤ k) (free : ¬ HasCycleWithIncidentChords G k)
    (dense : Dense G (k + 1)) : Fintype.card V ≤ population (k + 1) (heightBound (k + 1)) := by
  classical
  let h := k + 1
  obtain ⟨S, _, cost, fill⟩ := seed_exists G free univ
  rw [card_univ, mass_univ] at cost
  have small : S.card ≤ h ^ 2 := by unfold Dense at dense; dsimp [h]; nlinarith only [cost, dense]
  have bound (t : ℕ) : (layer G h S t).card ≤ population h t := by
    induction t with
    | zero => exact small
    | succ t ih =>
      exact (expand_card G hk free dense _).trans
        (Nat.add_le_add ih (Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide) ih)))
  let M := heightBound h
  let A := layer G h S M
  have closed : Closed G h A := by
    intro v count; by_contra out
    have mem : v ∈ layer G h S (M + 1) := mem_union_right _ (mem_filter.mpr ⟨mem_univ _, count⟩)
    obtain ⟨p, nd, ch, len, _⟩ := layer_path G h S M v mem out
    have big := height G hk free dense _ nd ch
    change (v :: p).length ≤ M at big; simp [len] at big
  have mem (t : ℕ) : S ⊆ layer G h S t := by
    induction t with
    | zero => exact Subset.rfl
    | succ t ih => exact ih.trans (layer_inc G h S t)
  have all := fill A closed (mem M)
  have full : Fintype.card V ≤ A.card := by simpa only [card_univ] using card_le_card all
  exact full.trans (bound M)

private def cutGraph (A : Finset V) : SimpleGraph V := SimpleGraph.fromRel fun a b => a ∈ A ∧ b ∉ A

omit [Fintype V] [DecidableEq V] in
private lemma cut_adj {A : Finset V} {v w : V} :
    (cutGraph A).Adj v w ↔ (v ∈ A ∧ w ∉ A) ∨ (v ∉ A ∧ w ∈ A) := by
  rw [cutGraph, SimpleGraph.fromRel_adj]; aesop

omit [DecidableEq V] in
/-- **Edge count of a complete bipartite cut.** On a finite vertex type `V`, join each vertex
of `A` to every vertex outside `A`, and add no other edges. The number of edges is
`A.card * (Fintype.card V - A.card)`.

Source: direct count for the lower bound discussed by T. F. Bloom,
[Erdős Problem 767](https://www.erdosproblems.com/767). -/
public lemma cut_edges (A : Finset V) :
    (SimpleGraph.fromRel (fun a b => a ∈ A ∧ b ∉ A)).edgeSet.ncard =
      A.card * (Fintype.card V - A.card) := by
  classical
  let H := cutGraph A
  have deg (v : V) : degOn H univ v = if v ∈ A then Aᶜ.card else A.card := by
    by_cases hv : v ∈ A
    · rw [ite_eq_left hv]; apply congrArg Finset.card; ext j; simp [nbr, H, cut_adj, hv]
    · rw [ite_eq_right hv]; apply congrArg Finset.card; ext j; simp [nbr, H, cut_adj, hv]
  have m := mass_univ H
  have sumA : ∑ v ∈ A, degOn H univ v = A.card * Aᶜ.card := by
    apply Eq.trans (sum_congr rfl (fun v hv => (deg v).trans (ite_eq_left hv))); simp
  have sumB : ∑ v ∈ Aᶜ, degOn H univ v = Aᶜ.card * A.card := by
    apply Eq.trans (sum_congr rfl (fun v hv => (deg v).trans (ite_eq_right (mem_compl.mp hv))))
    simp
  have total := Finset.sum_add_sum_compl A (fun v => degOn H univ v)
  change (∑ v, degOn H univ v) = 2 * H.edgeSet.ncard at m
  rw [← total, sumA, sumB, card_compl] at m
  change H.edgeSet.ncard = _; nlinarith only [m]

omit [Fintype V] in
private lemma alternate {A : Finset V} {u v : V} (p : (cutGraph A).Walk u v) :
    p.support.tail.countP (fun x => decide (x ∈ A)) + (if u ∈ A then 1 else 0) =
      p.support.tail.countP (fun x => decide (x ∉ A)) + (if v ∈ A then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u b v adj p ih =>
    simp only [Walk.support_cons, List.tail_cons]
    have split : p.support = b :: p.support.tail := by cases p <;> rfl
    have ca := congrArg (List.countP (fun x => decide (x ∈ A))) split
    have cb := congrArg (List.countP (fun x => decide (x ∉ A))) split
    simp only [List.countP_cons] at ca cb
    rcases cut_adj.mp adj with ⟨hu, hb⟩ | ⟨hu, hb⟩ <;> simp [hu, hb] at ca cb ih ⊢ <;> omega

omit [Fintype V] [DecidableEq V] in
private lemma cut_free {k : ℕ} {A : Finset V} (size : A.card ≤ k + 1) :
    ¬ HasCycleWithIncidentChords (cutGraph A) k := by
  classical
  let H := cutGraph A
  rintro ⟨v, c, hc, S, sz, chords⟩
  let L := c.support.tail
  have nd : L.Nodup := hc.support_nodup
  have eqn : c.support.toFinset = L.toFinset := by
    have mem : v ∈ L := c.end_mem_tail_support hc.not_nil
    have split : c.support = v :: c.support.tail := by cases c <;> rfl
    conv_lhs => rw [split, List.toFinset_cons]
    exact insert_eq_of_mem (List.mem_toFinset.mpr mem)
  have balance : (L.toFinset.filter (· ∈ A)).card = (L.toFinset.filter (· ∉ A)).card := by
    have h := alternate c
    simp only [Nat.add_right_cancel_iff] at h
    have card (P : V → Prop) [DecidablePred P] : (L.toFinset.filter P).card =
        L.countP (fun x => decide (P x)) := by
      have eq := congrArg Finset.card (List.toFinset_filter L (fun x => decide (P x)))
      simpa only [decide_eq_true_eq, List.toFinset_card_of_nodup (nd.filter _),
        List.countP_eq_length_filter] using eq.symm
    rw [card, card]; exact h
  have small : (L.toFinset.filter (· ∈ A)).card ≤ k + 1 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : L.toFinset.filter (· ∈ A) ⊆ A)).trans size
  have bound : degOn H c.support.toFinset v ≤ k + 1 := by
    rw [eqn]; by_cases hv : v ∈ A
    · apply (card_le_card (t := L.toFinset.filter (· ∉ A)) _).trans (balance ▸ small)
      intro x hx; obtain ⟨mem, adj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem, ((cut_adj.mp adj).resolve_right (fun e => e.1 hv)).2⟩
    · apply (card_le_card (t := L.toFinset.filter (· ∈ A)) _).trans small
      intro x hx; obtain ⟨mem, adj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem, ((cut_adj.mp adj).resolve_left (fun e => hv e.1)).2⟩
  let R := (c.finite_neighborSet_toSubgraph (w := v)).toFinset
  obtain ⟨two, sub, edge⟩ := rim H c hc
  have dis : Disjoint S R := disjoint_left.mpr fun x hx hr => (chords x hx).2.2 ((edge x).mp hr)
  have count : (S ∪ R).card ≤ degOn H c.support.toFinset v := by
    apply card_le_card (union_subset _ sub)
    intro x hx; exact mem_filter.mpr ⟨List.mem_toFinset.mpr (chords x hx).2.1,(chords x hx).1⟩
  rw [card_union_of_disjoint dis, sz, two] at count; omega

end Extremal

open Extremal in
/-- **Complete bipartite graphs avoiding incident chords.** For every natural number $k$, if one
part has at most $k+1$ vertices, the complete bipartite graph has no cycle with $k$ chords at one
vertex. The opposite part need not be finite. For $n\ge k+1$, this avoidance and the edge count in
`Extremal.cut_edges` give the lower-bound construction with part sizes $k+1$ and $n-k-1$.

Source: T. F. Bloom, [Erdős Problem 767](https://www.erdosproblems.com/767), for the lower bound
attributed to Erdős. -/
public theorem completeBipartiteGraph_avoids_incidentChords {X Y : Type*} [Fintype X] {k : ℕ}
    (small : Fintype.card X ≤ k + 1) :
    ¬ HasCycleWithIncidentChords (completeBipartiteGraph X Y) k := by
  classical
  let A : Finset (X ⊕ Y) := (Finset.univ : Finset X).map Function.Embedding.inl
  have eqn : cutGraph A = completeBipartiteGraph X Y := by
    ext a b
    rw [cut_adj, completeBipartiteGraph_adj]
    cases a <;> cases b <;> simp [A, Finset.mem_map]
  rw [← eqn]
  apply cut_free
  simpa [A] using small

open Extremal in
/--
Resolved true: Jiang proved `g_k(n) = (k + 1) n - (k + 1)²` for every positive `k` and all `n ≥ 3k +
3` (Pósa had the case `g_1(n) = 2n - 4` for `n ≥ 4`); erdosproblems.com/767 lists the problem as
proved. Source: T. F. Bloom, Erdős Problems, Problem #767, https://www.erdosproblems.com/767 (status
PROVED); resolution: T. Jiang, A note on a conjecture about cycles with many incident chords, J.
Graph Theory 46 (2004), 180-182, abstract: with g_k(n) the maximum number of edges of a graph on n
vertices with no cycle having k chords incident to a vertex on the cycle, the conjecture that g_k(n)
= (k + 1)n - (k + 1)² for all n ≥ n(k) holds with n(k) ≤ 3k + 3 (positive integers n, k),
https://doi.org/10.1002/jgt.10179.
-/
public theorem incidentChordsExtremalNumber_holds : incidentChordsExtremalNumber := by
  classical
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop
    (max (k + 1) (population (k + 1) (heightBound (k + 1)) + 1))] with n hn
  have large : population (k + 1) (heightBound (k + 1)) < n := by omega
  refine ⟨?_, ?_⟩
  · intro G free
    by_contra! many
    have dense : Extremal.Dense G (k + 1) := by
      unfold Extremal.Dense; simp only [Fintype.card_fin]; omega
    have bound := order_bound G hk free dense; simp only [Fintype.card_fin] at bound; omega
  · obtain ⟨A,_,size⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
      (show k + 1 ≤ Finset.univ.card by rw [Finset.card_fin]; omega)
    exact ⟨cutGraph A, cut_free size.le,
      by rw [cutGraph, cut_edges A, size, Fintype.card_fin, Nat.mul_sub, pow_two]⟩

end MathlibExt.GraphTheory.CycleIncidentChordsErdosProblem767Wanted
