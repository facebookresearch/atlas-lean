/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Matching
import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity

/-!
# SAT reduces to MINIMUM K-CONNECTED SUBGRAPH

This module proves `satDec_polyManyOneRed_minimumKConnectedSubgraph`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

section Helpers

open SimpleGraph
open scoped BigOperators

private theorem interior_support {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsHamiltonianCycle) (v : V) :
    v ∈ c.tail.dropLast.support ↔ v ≠ a := by
  have hn : ¬ c.tail.Nil := by
    intro h
    have := hc.three_le_length
    have := SimpleGraph.Walk.length_tail_add_one hc.not_nil
    have hz := h.length_eq_zero
    omega
  have hs := c.tail.support_dropLast_concat hn
  have hd := hc.isHamiltonian_tail.isPath.support_nodup
  rw [← hs] at hd
  constructor
  · intro hv heq
    subst v
    exact (List.nodup_append.mp hd).2.2 _ hv _ (by simp) rfl
  · intro hv
    have hm := hc.isHamiltonian_tail.mem_support v
    rw [← hs, List.mem_append, List.mem_singleton] at hm
    exact hm.resolve_right hv

private theorem cycle_vertexConnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} {c : G.Walk a a} (hc : c.IsHamiltonianCycle)
    (hcard : 2 < Fintype.card V) : G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  refine ⟨hcard, hc.isHamiltonian_tail.connected, fun v => ?_⟩
  let r := c.rotate v (hc.mem_support v)
  have hr : r.IsHamiltonianCycle := hc.rotate _
  let S : Set V := (↑({v} : Finset V) : Set V)ᶜ
  have hm : ∀ w ∈ r.tail.dropLast.support, w ∈ S := fun w hw => by
    simpa [S] using (interior_support hr w).mp hw
  let p := r.tail.dropLast.induce S hm
  have hs (u : S) : u ∈ p.support := by
    simp only [p, Walk.support_induce, List.mem_attachWith]
    apply (interior_support hr _).mpr
    simpa [S] using u.property
  exact { preconnected := fun u w => Walk.reachable_of_mem_support (hs u) (hs w)
          nonempty := ⟨⟨_, hm _ (Walk.start_mem_support _)⟩⟩ }

private theorem budget_cycle {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hc : G.IsVertexConnected 2) (hb : G.edgeSet.ncard ≤ Fintype.card V) (a : V) :
    ∃ c : G.Walk a a, c.IsHamiltonianCycle := by
  classical
  have hs := G.sum_degrees_eq_twice_card_edges
  have he : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [he] at hs
  have hd (v : V) : G.degree v = 2 := by
    have hle (w : V) : 2 ≤ G.degree w := hc.two_le_degree w
    have hsum : ∑ w ∈ (Finset.univ.erase v), 2 ≤
        ∑ w ∈ (Finset.univ.erase v), G.degree w :=
      Finset.sum_le_sum fun w _ => hle w
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hsum
    change (Fintype.card V - 1) * 2 ≤ ∑ w ∈ Finset.univ.erase v, G.degree w at hsum
    have h := Finset.sum_erase_add Finset.univ (fun w => G.degree w) (Finset.mem_univ v)
    have hcard := hc.card_gt
    have hv := hle v
    have hpred : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel (by omega)
    omega
  have hcyc : G.IsCycles := fun v _ => (G.ncard_neighborSet v).trans (hd v)
  have ha : a ∈ (G.connectedComponentMk a).supp := by simp
  have hn : (G.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [G.ncard_neighborSet, hd]; decide)
  obtain ⟨c, hcycle, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
  refine ⟨c, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hcycle, fun v => ?_⟩⟩
  rw [← c.mem_verts_toSubgraph, hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact hc.connected (by decide) _ _

open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible HamiltonianPathUndirectedInstance)

/-- **Spokes of a cone.** For a natural number $n$, the list $(0, n), (1, n), \dots, (n - 1, n)$ of
pairs of natural numbers, which is empty when $n = 0$. As edges, these pairs join the vertex $n$ to
each of the vertices $0, \dots, n - 1$. -/
def spokes (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun v => (v, n)

/-- **Cone instances of MINIMUM K-CONNECTED SUBGRAPH.** An instance of MINIMUM K-CONNECTED SUBGRAPH
is a quadruple $(m, F, K, B)$ of a number $m$ of vertices, a finite list $F$ of pairs of natural
numbers, the edges, a connectivity $K$ and an edge budget $B$. For a natural number $n$ and a
finite list $E$ of pairs of natural numbers, the cone instance has $m = n + 1$, and $F$ is the list
$(0, n), \dots, (n - 1, n)$ followed by $E$. If $n = 1$, then $K = B = 1$; otherwise $K = 2$ and
$B = n + 1$. -/
abbrev cone (n : ℕ) (es : List (ℕ × ℕ)) : MinimumKConnectedSubgraphInstance :=
  (n + 1, spokes n ++ es, if n = 1 then 1 else 2, if n = 1 then 1 else n + 1)

private theorem mem_spokes {n u v : ℕ} : (u, v) ∈ spokes n ↔ u < n ∧ v = n := by
  simp only [spokes, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, hu, hv⟩ => ⟨hu ▸ hi, hv.symm⟩, fun ⟨hu, hv⟩ => ⟨u, hu, rfl, hv.symm⟩⟩

/-- **Well-formed cone instances of MINIMUM K-CONNECTED SUBGRAPH.** Call a finite list of pairs of
natural numbers a simple edge list on $m$ vertices when it has no repeated entries and, for every
entry $(u, v)$, $u < m$, $v < m$, $u \ne v$ and the reversed pair $(v, u)$ is not in the list. An
instance of MINIMUM K-CONNECTED SUBGRAPH with $m$ vertices, edge list $F$, connectivity $K$ and
edge budget $B$ is well formed when $F$ is a simple edge list on $m$ vertices, $0 < K \le m$, and
$B$ is positive and at most the length of $F$.

Let $n > 0$, let $E$ be a finite list of pairs of natural numbers, let $m = n + 1$, and let $F$ be
the list $(0, n), \dots, (n - 1, n)$ followed by $E$. Let $K = B = 1$ if $n = 1$, and let $K = 2$
and $B = n + 1$ otherwise. This instance is well formed exactly when $E$ is a simple edge list on
$n$ vertices and, in addition, $n = 1$ or $E$ is nonempty. -/
theorem cone_edge_conditions {n : ℕ} {es : List (ℕ × ℕ)} (h : 0 < n) :
    WellFormed (cone n es) ↔ HamiltonianPathUndirected.WellFormed (n, es) ∧
      (n = 1 ∨ es ≠ []) := by
  have hlen : (spokes n).length = n := by simp [spokes]
  change ((spokes n ++ es).Nodup ∧
    (∀ e ∈ spokes n ++ es, e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ spokes n ++ es)) ∧
    0 < (if n = 1 then 1 else 2) ∧ (if n = 1 then 1 else 2) ≤ n + 1 ∧
    0 < (if n = 1 then 1 else n + 1) ∧ (if n = 1 then 1 else n + 1) ≤ (spokes n ++ es).length ↔ _
  constructor
  · rintro ⟨⟨hd, he⟩, _, _, _, hb⟩
    have hs := List.nodup_append.mp hd
    refine ⟨⟨h, hs.2.1, ?_⟩, ?_⟩
    · rintro ⟨u, v⟩ hm
      have ⟨hu, hv, huv, hr⟩ := he (u, v) (List.mem_append_right _ hm)
      simp only at hu hv huv hr
      have hvr : v ≠ n := fun hvn => by
        subst v
        exact hs.2.2 _ (mem_spokes.mpr ⟨by omega, rfl⟩) _ hm rfl
      have hur : u ≠ n := fun hun => by
        subst u
        exact hr (List.mem_append_left _ (mem_spokes.mpr ⟨by omega, rfl⟩))
      exact ⟨by omega, by omega, huv, fun hr' => hr (List.mem_append_right _ hr')⟩
    · by_cases hn : n = 1
      · exact Or.inl hn
      · right
        intro he
        simp [hn, he, hlen] at hb
  · rintro ⟨⟨_, hd, he⟩, hb⟩
    have hdis {u v : ℕ} (hs : (u, v) ∈ spokes n) (hm : (u, v) ∈ es) : False := by
      have := (he _ hm).2.1
      have := (mem_spokes.mp hs).2
      omega
    refine ⟨⟨List.nodup_append.mpr ⟨?_, hd, ?_⟩, ?_⟩, ?_⟩
    · exact List.nodup_range.map (fun _ _ heq => congrArg Prod.fst heq)
    · rintro ⟨u, v⟩ hs _ hm rfl
      exact hdis hs hm
    · rintro ⟨u, v⟩ hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hu, hv⟩ := mem_spokes.mp hm
        subst v
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (Nat.lt_irrefl n) (mem_spokes.mp hr).1
        · exact (Nat.lt_irrefl n) (he _ hr).1
      · obtain ⟨hu, hv, huv, hr⟩ := he _ hm
        exact ⟨by omega, by omega, huv, fun hm' =>
          (List.mem_append.mp hm').elim (fun hs => by have := (mem_spokes.mp hs).2; omega) hr⟩
    · by_cases hn : n = 1
      · simp [hn, spokes]
      · have hl := List.length_pos_iff.mpr (hb.resolve_left hn)
        simp only [hn, ite_false, List.length_append, hlen]
        omega

private theorem cone_old_adj {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (cone n es)).Adj u.castSucc v.castSucc ↔
      (HamiltonianPathUndirected.Graph (n, es)).Adj u v := by
  change (u.castSucc ≠ v.castSucc ∧
    ((u.val, v.val) ∈ spokes n ++ es ∨ (v.val, u.val) ∈ spokes n ++ es)) ↔
    (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es))
  simp [List.mem_append, mem_spokes, Nat.ne_of_lt u.isLt, Nat.ne_of_lt v.isLt]

private theorem cone_spoke_adj {n : ℕ} {es : List (ℕ × ℕ)} (v : Fin n) :
    (Graph (cone n es)).Adj (Fin.last n) v.castSucc := by
  change (Fin.last n ≠ v.castSucc) ∧
    ((n, v.val) ∈ spokes n ++ es ∨ (v.val, n) ∈ spokes n ++ es)
  refine ⟨?_, Or.inr (List.mem_append_left _ (mem_spokes.mpr ⟨v.isLt, rfl⟩))⟩
  intro he
  exact Nat.ne_of_lt v.isLt (congrArg Fin.val he).symm

/-- **Two-connected spanning subgraphs of cones from Hamiltonian paths.** Let $n > 1$ and let $E$ be
a finite list of pairs of natural numbers. Let $G$ be the graph on $\{0, \dots, n - 1\}$ in which
distinct vertices $u$ and $v$ are adjacent when $(u, v)$ or $(v, u)$ is in $E$, and let $G'$ be the
graph obtained from $G$ by adding a vertex $n$ adjacent to every vertex of $G$. If $G$ has a
Hamiltonian path, then $G'$ has a spanning subgraph with at most $n + 1$ edges that stays connected
after the removal of any set of fewer than two vertices. -/
theorem cone_forward {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (hp : HamiltonianPathUndirectedFeasible (n, es)) :
    MinimumKConnectedSubgraphFeasible (cone n es) := by
  classical
  obtain ⟨p, hnodup, hlen, hall, hadj⟩ := hp
  change p.length = n at hlen
  let G : SimpleGraph (Fin (n + 1)) := Graph (cone n es)
  let a := Fin.last n
  let q : List (Fin (n + 1)) := p.map Fin.castSucc
  have hq : q.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    simpa [q] using cone_old_adj.mpr (hadj j (by simpa [q] using hj))
  have hsp (v : Fin (n + 1)) (hv : v ∈ q) : G.Adj a v := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact cone_spoke_adj w
  have hl : (a :: (q ++ [a])).IsChain G.Adj := by
    have hne : q ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [q, hlen] at this
      omega
    change ([a] ++ (q ++ [a])).IsChain G.Adj
    apply List.isChain_append.mpr
    refine ⟨.singleton _, List.isChain_append.mpr ⟨hq, .singleton _, ?_⟩, ?_⟩
    · intro u hu v hv
      have hv' : v = a := (Option.some.inj hv).symm
      subst v
      exact (hsp _ (List.mem_of_mem_getLast? hu)).symm
    · intro u hu v hv
      have hu' : u = a := (Option.some.inj hu).symm
      subst u
      apply hsp
      apply List.mem_of_mem_head?
      cases hhead : q.head? with
      | none => exact (hne (List.head?_eq_none_iff.mp hhead)).elim
      | some w =>
        rw [List.head?_append, hhead] at hv
        exact hv
  have hlast : (a :: (q ++ [a])).getLast (List.cons_ne_nil _ _) = a :=
    List.getLast_concat (l := a :: q)
  let c : G.Walk a a := (Walk.ofSupport _ (List.cons_ne_nil _ _) hl).copy rfl hlast
  have hs : c.support = a :: (q ++ [a]) :=
    (Walk.support_copy _ _ _).trans (Walk.support_ofSupport _ _)
  have hlenC : c.length = n + 1 := by
    have he := c.length_support
    rw [hs] at he
    simp only [List.length_cons, List.length_append, List.length_nil, q, List.length_map,
      hlen] at he
    omega
  have hnil : ¬ c.Nil := by intro h; have := h.length_eq_zero; omega
  have htail : c.tail.support = q ++ [a] := by
    rw [Walk.support_tail_of_not_nil _ hnil, hs]
    rfl
  have hham : c.IsHamiltonianCycle := by
    apply (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support).mpr
    refine ⟨(Walk.isCycle_iff_isPath_tail_and_le_length).mpr ⟨Walk.IsPath.mk' ?_, by omega⟩, ?_⟩
    · rw [htail, List.nodup_append]
      refine ⟨hnodup.map (Fin.castSucc_injective n), by simp, ?_⟩
      intro v hv w hw he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      have hw' : w = a := List.mem_singleton.mp hw
      exact Nat.ne_of_lt u.isLt (congrArg Fin.val (he.trans hw'))
    · intro v
      refine Fin.lastCases ?_ (fun w => ?_) v
      · rw [hs]
        exact List.mem_cons_self
      · rw [hs]
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (f := Fin.castSucc) (hall w)))
  let H := c.toSubgraph.spanningCoe
  have sub : H ≤ G := fun _ _ h => c.toSubgraph.adj_sub h
  have hed : H.edgeSet = c.edgeSet :=
    (Subgraph.edgeSet_spanningCoe _).trans (c.edgeSet_toSubgraph)
  have hm (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    rw [hed]
    exact he
  have hcH : (c.transfer H hm).IsHamiltonianCycle := hham.transfer hm
  refine ⟨H, sub, ?_, ?_⟩
  · change H.edgeSet.ncard ≤ if n = 1 then 1 else n + 1
    rw [hed, hham.isCycle.isTrail.ncard_edgeSet, hlenC, ite_eq_right (by omega)]
  · have hc := cycle_vertexConnected hcH (by rw [Fintype.card_fin]; omega)
    simpa only [ite_eq_right (show n ≠ 1 by omega)] using hc.2

/-- **Hamiltonian paths from two-connected spanning subgraphs of cones.** Let $n > 1$ and let $E$ be
a finite list of pairs of natural numbers. Let $G$ be the graph on $\{0, \dots, n - 1\}$ in which
distinct vertices $u$ and $v$ are adjacent when $(u, v)$ or $(v, u)$ is in $E$, and let $G'$ be the
graph obtained from $G$ by adding a vertex $n$ adjacent to every vertex of $G$. If $G'$ has a
spanning subgraph with at most $n + 1$ edges that stays connected after the removal of any set of
fewer than two vertices, then $G$ has a Hamiltonian path. -/
theorem cone_backward {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (hp : MinimumKConnectedSubgraphFeasible (cone n es)) :
    HamiltonianPathUndirectedFeasible (n, es) := by
  classical
  obtain ⟨H, hsub, hb, hc⟩ := hp
  have hn' : n ≠ 1 := by omega
  have hconn : H.IsVertexConnected 2 := by
    refine ⟨?_, by simpa [hn'] using hc⟩
    rw [Fintype.card_fin]
    change 2 < n + 1
    omega
  obtain ⟨c, hcycle⟩ := budget_cycle hconn (by simpa [cone, hn'] using hb) (Fin.last n)
  let w := c.tail.dropLast
  have hmem (v : Fin (n + 1)) : v ∈ w.support ↔ v ≠ Fin.last n := interior_support hcycle v
  have hlt (v : Fin (n + 1)) (hv : v ∈ w.support) : v.val < n := by
    have he := (hmem v).mp hv
    contrapose! he
    exact Fin.ext (by have := v.isLt; simpa using (show v.val = n by omega))
  let p : List (Fin n) := (w.support.attachWith _ hlt).map fun v => ⟨v.1.val, v.2⟩
  have hm : p.map Fin.castSucc = w.support := by
    simp only [p, List.map_map]
    exact List.attachWith_map_subtype_val hlt
  have hd : w.support.Nodup := hcycle.isCycle.isPath_tail.dropLast.support_nodup
  have hdp : p.Nodup := List.Nodup.of_map Fin.castSucc (hm ▸ hd)
  have hall (v : Fin n) : v ∈ p := by
    have hv : v.castSucc ∈ p.map Fin.castSucc := by
      rw [hm, hmem]
      intro he
      exact Nat.ne_of_lt v.isLt (congrArg Fin.val he)
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hv
    exact Fin.castSucc_injective n he ▸ hu
  refine ⟨p, hdp, ?_, hall, ?_⟩
  · have he : p.toFinset = Finset.univ := Finset.eq_univ_of_forall fun v => by simpa using hall v
    simpa [List.toFinset_card_of_nodup hdp] using congrArg Finset.card he
  · intro j hj
    have hw := w.isChain_adj_support
    rw [← hm, List.isChain_iff_getElem] at hw
    have hj' : j + 1 < (p.map Fin.castSucc).length := by
      simpa only [List.length_map] using hj
    specialize hw j hj'
    simp only [List.getElem_map] at hw
    exact cone_old_adj.mp (hsub hw)

/-- **Edge bound for graphs with a Hamiltonian path.** Let $n > 1$ and let $E$ be a finite list of
pairs of natural numbers. If the graph on $\{0, \dots, n - 1\}$ in which distinct vertices $u$ and
$v$ are adjacent when $(u, v)$ or $(v, u)$ is in $E$ has a Hamiltonian path, then $n$ is at most
twice the length of $E$. -/
theorem path_endpoints_bound {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 < n)
    (hp : HamiltonianPathUndirectedFeasible (n, es)) : n ≤ 2 * es.length := by
  obtain ⟨p, _, hlen, hall, hadj⟩ := hp
  change p.length = n at hlen
  let endpoints := es.flatMap fun e => [e.1, e.2]
  have hsub : List.range n ⊆ endpoints := by
    intro v hv
    let w : Fin n := ⟨v, List.mem_range.mp hv⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hall w)
    let j := if i = 0 then 0 else i - 1
    have hj : j + 1 < p.length := by dsimp [j]; split <;> omega
    have hm : p[j] = w ∨ p[j + 1] = w := by
      by_cases hz : i = 0
      · left
        simpa [j, hz] using he
      · right
        have hji : j + 1 = i := by simp [j, hz]; omega
        simpa only [hji] using he
    have hh := hadj j hj
    change _ ∧ ((p[j].val, p[j + 1].val) ∈ es ∨ (p[j + 1].val, p[j].val) ∈ es) at hh
    rcases hh.2 with ha | ha
    · exact List.mem_flatMap.mpr ⟨_, ha, by rcases hm with hm | hm <;> simp [hm, w]⟩
    · exact List.mem_flatMap.mpr ⟨_, ha, by rcases hm with hm | hm <;> simp [hm, w]⟩
  have hl : endpoints.length = 2 * es.length := by
    simp [endpoints, List.length_flatMap, List.sum_replicate, Nat.mul_comm]
  simpa [hl] using List.nodup_range.length_le_of_subset hsub

private theorem singleton_feasible (es : List (ℕ × ℕ)) :
    HamiltonianPathUndirectedFeasible (1, es) := by
  refine ⟨[0], by simp, rfl, fun v => List.mem_singleton.mpr (Subsingleton.elim v _), ?_⟩
  intro j hj
  simp at hj

private theorem singleton_cone_feasible (es : List (ℕ × ℕ)) :
    MinimumKConnectedSubgraphFeasible (cone 1 es) := by
  classical
  let H : SimpleGraph (Fin 2) := ⊤
  refine ⟨H, ?_, ?_, ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v
    · exact (h rfl).elim
    · exact (cone_spoke_adj (es := es) (0 : Fin 1)).symm
    · exact cone_spoke_adj (es := es) (0 : Fin 1)
    · exact (h rfl).elim
  · change H.edgeSet.ncard ≤ 1
    rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
    change (⊤ : SimpleGraph (Fin 2)).edgeFinset.card ≤ 1
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  · intro S hS
    change S.card < 1 at hS
    rw [Finset.card_eq_zero.mp (by omega : S.card = 0)]
    rw [show ((↑(∅ : Finset (Fin 2)) : Set (Fin 2))ᶜ) = Set.univ by
      rw [Finset.coe_empty, Set.compl_empty]]
    exact H.induceUnivIso.connected_iff.mpr SimpleGraph.connected_top

open MetaMathlibExt.BitstringEncoding Computability
open ComplexityTheory
open Cslib.Complexity.PolynomialEncoding (decode_list_delimit decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)
open CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private theorem decode_encodeNat' (n : ℕ) : decodeNat (encodeNat n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

private theorem polyLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  convert polyFramedLength.comp polyFirstFrame using 2 with x
  exact (List.append_nil (delimit (encodeNat x.length)) ▸ firstFrame_delimit _ []).symm

private def spokeBlock (x : Bits) (i : ℕ) : Bits :=
  if i < decodeNat (firstFrame x) then
    delimit (delimit (encodeNat i) ++ firstFrame x)
  else []

private theorem polySpokeBlock :
    IsPolyTime (fun s => spokeBlock (afterFrame s) (firstFrame s).length) := by
  have hi := polyFirstFrame.comp polyLength
  have hn := polyAfterFrame.comp polyFirstFrame
  have hg := polyNatLt hi hn
  have hf := (polyPack hi hn).comp polyDelimit
  simpa [spokeBlock, Function.comp_def, decode_encodeNat'] using
    polyIte hg hf (polyConst [])

-- The range is bounded by the input length even when the binary vertex count is large.
private def cap (x : Bits) : ℕ := 2 * x.length + 1

private def spokeBits (x : Bits) : Bits := (List.range (cap x)).flatMap (spokeBlock x)

private theorem polySpokeBits : IsPolyTime spokeBits := by
  apply polyFlatMapRange _ polySpokeBlock
  convert polySize (Polynomial.C 2 * Polynomial.X + 1) using 2 with x
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  rfl

private def successorBits (x : Bits) : Bits := encodeNat (decodeNat (firstFrame x) + 1)

private theorem polySuccessorBits : IsPolyTime successorBits := by
  unfold successorBits
  simpa only [decode_encodeNat'] using
    polyEncodeAdd polyFirstFrame (polyConst (encodeNat 1))

private def singletonCount (x : Bits) : Bool := decide (decodeNat (firstFrame x) = 1)

private theorem polySingletonCount : IsPolyTime singletonCount := by
  unfold singletonCount
  simpa only [decode_encodeNat'] using
    polyNatEq polyFirstFrame (polyConst (encodeNat 1))

private def coneBits (x : Bits) : Bits :=
  delimit (successorBits x) ++
    (delimit (spokeBits x ++ afterFrame x) ++
      (if singletonCount x then delimit (encodeNat 1) ++ encodeNat 1
        else delimit (encodeNat 2) ++ successorBits x))

private theorem polyConeBits : IsPolyTime coneBits :=
  polyPack polySuccessorBits (polyPack (polyAppend polySpokeBits polyAfterFrame)
    (polyIte polySingletonCount (polyConst _)
      (polyAppend (polyConst _) polySuccessorBits)))

private def inRange (x : Bits) : Bool := decide (decodeNat (firstFrame x) < cap x + 1)

private theorem polyInRange : IsPolyTime inRange := by
  have h : IsPolyTime (fun x : Bits => encodeNat (cap x + 1)) := by
    have hsize := polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
    convert hsize.comp polyLength using 2 with x
    rw [Function.comp_apply, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rfl
  unfold inRange
  simpa only [decode_encodeNat'] using polyNatLt polyFirstFrame h

private def convert (x : Bits) : Bits :=
  if (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome then
    if (firstFrame x).isEmpty then []
    else if inRange x then coneBits x else []
  else []

private theorem polyConvert : IsPolyTime convert :=
  polyIte
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ polyId)
    (polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst [])
      (polyIte polyInRange polyConeBits (polyConst []))) (polyConst [])

private theorem decode_pair_prefix {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Bits} {a : α} {b : β}
    (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
      | some a', some b' => some (a', b')
      | _, _ => none) = _
  simp only [undelimit_delimit, ha, hb]

private theorem decode_spokeBits {x : Bits} {n : ℕ} {r : Bits} {es : List (ℕ × ℕ)}
    (hn : decodeNat (firstFrame x) = n) (hcap : n ≤ cap x)
    (hr : bitDecode r = some es) :
    bitDecode (spokeBits x ++ r) = some (spokes n ++ es) := by
  have hfilter (m : ℕ) :
      (List.range m).flatMap (spokeBlock x) =
        (List.range (min m n)).flatMap (fun i =>
          delimit (delimit (encodeNat i) ++ firstFrame x)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases hm : m < n
      · rw [Nat.min_eq_left (by omega : m ≤ n), Nat.min_eq_left (by omega : m + 1 ≤ n),
          List.range_succ, List.flatMap_append]
        simp [spokeBlock, hn, hm]
      · rw [Nat.min_eq_right (by omega : n ≤ m), Nat.min_eq_right (by omega : n ≤ m + 1)]
        simp [spokeBlock, hn, hm]
  rw [spokeBits, hfilter, Nat.min_eq_right hcap, spokes]
  generalize List.range n = vs
  induction vs with
  | nil => simpa using hr
  | cons i vs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.append_assoc]
    have hi : bitDecode (α := ℕ) (encodeNat i) = some i := bitDecode_bitEncode i
    rw [decode_list_delimit, ih, decode_pair_prefix hi
      (show bitDecode (firstFrame x) = some n from congrArg some hn)]
    rfl

private theorem decode_coneBits {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (h : bitDecode x = some (n, es)) (hcap : n ≤ cap x) :
    bitDecode (coneBits x) = some (cone n es) := by
  obtain ⟨hn, hes⟩ := decode_pair_fields h
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hspokes := decode_spokeBits hn' hcap hes
  have hsucc : bitDecode (successorBits x) = some (n + 1) := by
    rw [successorBits, hn']
    exact bitDecode_bitEncode _
  unfold coneBits cone singletonCount
  rw [hn']
  by_cases he : n = 1
  · simp only [he, decide_true, ite_true] at hsucc hspokes ⊢
    exact decode_pair_prefix hsucc (decode_pair_prefix hspokes
      (decode_pair_prefix (bitDecode_bitEncode (1 : ℕ)) (bitDecode_bitEncode (1 : ℕ))))
  · simp only [he, decide_false, ite_false]
    exact decode_pair_prefix hsucc (decode_pair_prefix hspokes
      (decode_pair_prefix (bitDecode_bitEncode (2 : ℕ)) hsucc))

private theorem convert_correct (x : Bits) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
      minimumKConnectedSubgraphDec (convert x) := by
  have hnil : bitDecode (α := MinimumKConnectedSubgraphInstance) [] = none := rfl
  cases hd : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [convert, HamiltonianPathUndirected.hamiltonianPathUndirectedDec,
      minimumKConnectedSubgraphDec, hd, hnil]
  | some g =>
    obtain ⟨n, es⟩ := g
    obtain ⟨hp, hr⟩ := decode_pair_fields hd
    have hn : decodeNat (firstFrame x) = n := Option.some.inj hp
    have hle := (decoded_list_length_le hr).trans (length_afterFrame_le x)
    have hzero : (firstFrame x).isEmpty = true ↔ n = 0 := by
      rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, hn]
    rw [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, hd]
    by_cases hz : n = 0
    · have hempty := hzero.mpr hz
      simp [convert, hd, hempty, minimumKConnectedSubgraphDec, hnil,
        HamiltonianPathUndirected.WellFormed, hz]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hz
      have hempty : (firstFrame x).isEmpty = false := Bool.eq_false_iff.mpr (hz ∘ hzero.mp)
      by_cases hc : n ≤ cap x
      · have hrange : inRange x = true := by
          simp only [inRange, hn, decide_eq_true_eq]
          omega
        simp only [convert, hd, Option.isSome_some, ite_true, hempty, Bool.false_eq_true,
          ite_false, hrange]
        rw [minimumKConnectedSubgraphDec, decode_coneBits hd hc, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, cone_edge_conditions hpos]
        constructor
        · rintro ⟨hw, hf⟩
          by_cases he : n = 1
          · exact ⟨⟨hw, Or.inl he⟩, he.symm ▸ singleton_cone_feasible es⟩
          · have hb := path_endpoints_bound (by omega : 1 < n) hf
            refine ⟨⟨hw, Or.inr ?_⟩, cone_forward (by omega) hf⟩
            intro he'
            simp [he'] at hb
            omega
        · rintro ⟨⟨hw, _⟩, hf⟩
          refine ⟨hw, ?_⟩
          by_cases he : n = 1
          · exact he.symm ▸ singleton_feasible es
          · exact cone_backward (by omega) hf
      · have hrange : inRange x = false := by
          simp only [inRange, hn, decide_eq_false_iff_not]
          omega
        simp only [convert, hd, Option.isSome_some, ite_true, hempty, hrange,
          Bool.false_eq_true, ite_false, minimumKConnectedSubgraphDec, hnil,
          decide_eq_false_iff_not]
        rintro ⟨_, hf⟩
        have hbig : 1 < n := by unfold cap at hc; omega
        have hb := path_endpoints_bound hbig hf
        unfold cap at hc
        omega

end Helpers

/-- **SAT reduces to MINIMUM K-CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT31]; Karp (1972); Khuller and
Vishkin (1994). -/
public theorem satDec_polyManyOneRed_minimumKConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumKConnectedSubgraphDec
    := by
  obtain ⟨reduce, hpoly, hcorrect⟩ :=
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
  exact ⟨convert ∘ reduce, hpoly.comp polyConvert, fun x =>
    (hcorrect x).trans (convert_correct (reduce x))⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph
