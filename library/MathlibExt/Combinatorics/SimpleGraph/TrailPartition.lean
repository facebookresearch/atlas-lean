/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerCircuit
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Partitions of the edges of a finite connected graph into trails

An edge partition cannot use fewer than half as many trails as there are odd vertices.
For the reverse bound, join the odd vertices to a new vertex, take an Euler circuit, and
cut it at each visit to the new vertex. The all-even case uses one circuit unless the
original edge set is empty.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **A walk with both endpoints bundled.** Different members of a trail decomposition
may start and end at different vertices. The trail and nonemptiness conditions are imposed
by the partition predicate.

Source: Cashman, de Felice and Kissinger, [§3.2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4),
for trail decompositions; the dependent walk representation is used here. -/
structure TrailPiece where
  /-- Initial vertex. -/
  start : V
  /-- Final vertex. -/
  stop : V
  /-- The actual walk in the original graph. -/
  walk : G.Walk start stop

/-- **Partition into nonempty trails.** Every piece takes at least one step. Concatenating
their edge lists (not the walks) gives a list without repetitions containing every graph
edge. Thus no edge repeats either inside one trail or between different trails.

Source: Cashman et al., [§3.2, Theorem 2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4),
for the edge partition convention. -/
def IsTrailPartition (L : List G.TrailPiece) : Prop :=
  (∀ p ∈ L, p.walk.edges ≠ []) ∧ (L.flatMap (fun p => p.walk.edges)).Nodup ∧
    ∀ e ∈ G.edgeSet, e ∈ L.flatMap (fun p => p.walk.edges)

variable {G}

/-- **Each piece in an edge partition is a Mathlib trail.** Its walk has no repeated edge.

Source: Cashman et al., [§3.2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4), for
partitioning edges into trails. -/
theorem IsTrailPartition.isTrail {L : List G.TrailPiece} (h : G.IsTrailPartition L)
    {p : G.TrailPiece} (hp : p ∈ L) : p.walk.IsTrail := by
  exact ⟨(List.nodup_flatMap.mp h.2.1).1 p hp⟩

private theorem even_flat {L : List G.TrailPiece} [DecidableEq V] (x : V)
    (h : ∀ p ∈ L, p.walk.IsTrail) (hn : ∀ p ∈ L, x ≠ p.start ∧ x ≠ p.stop) :
    Even ((L.flatMap (fun p => p.walk.edges)).countP (x ∈ ·)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons, List.countP_append]
    have hp := hn p (by simp)
    have he := ((h p (by simp)).even_countP_edges_iff x).mpr (fun _ => hp)
    exact he.add (ih (fun q hq => h q (by simp [hq])) (fun q hq => hn q (by simp [hq])))

private theorem odd_subset_ends [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : List G.TrailPiece} (h : G.IsTrailPartition L) :
    Finset.univ.filter (fun v => Odd (G.degree v)) ⊆
      (L.flatMap (fun p => [p.start, p.stop])).toFinset := by
  let E := L.flatMap (fun p => p.walk.edges)
  have eq : (⟨(E : Multiset (Sym2 V)), h.2.1⟩ : Finset _) = G.edgeFinset := by
    ext e; change e ∈ E ↔ e ∈ G.edgeFinset; rw [mem_edgeFinset]
    constructor
    · intro he; obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
      exact p.walk.edges_subset_edgeSet hep
    · exact h.2.2 e
  have count (x : V) : E.countP (x ∈ ·) = G.degree x := by
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, ← eq]
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]; rfl
  let ends := L.flatMap (fun p => [p.start, p.stop])
  intro v hv; by_contra hn
  have hne (p) (hp : p ∈ L) : v ≠ p.start ∧ v ≠ p.stop := by
    constructor <;> rintro rfl <;> apply hn <;> apply List.mem_toFinset.mpr <;>
      exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have hev := even_flat v (fun _ hp => h.isTrail hp) hne
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨j, hj⟩ := hev
  have := count v; change E.countP (v ∈ ·) = j + j at hj; omega

/-- **Odd vertices force trail endpoints.** Twice the number of trails in any edge
partition bounds the number of odd-degree vertices, without a connectivity assumption.

Source: Cashman et al., [§3.2, proof of Theorem 2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4),
for the endpoint lower bound. -/
theorem IsTrailPartition.card_odd_le [Fintype V] [DecidableRel G.Adj]
    {L : List G.TrailPiece} (h : G.IsTrailPartition L) :
    (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 2 * L.length := by
  classical
  have bound := (Finset.card_le_card (odd_subset_ends h)).trans (List.toFinset_card_le _)
  simpa [List.length_flatMap, Nat.mul_comm] using bound

/-- **At equality the trail endpoints pair up the odd vertices.** If the number of odd
vertices equals twice the number of trails, then no endpoint is repeated and the set of
endpoints is exactly the set of odd-degree vertices. In particular, this applies to a
minimum partition in the connected case with at least one odd vertex.

Source: Cashman et al., [§3.2, Theorem 2 and Proposition 1, pp. 4–5](https://arxiv.org/pdf/2508.18375v1#page=4),
for the endpoint constraint. The statement here is the equality case of the counting bound. -/
theorem IsTrailPartition.endpoints_of_card_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {L : List G.TrailPiece} (h : G.IsTrailPartition L)
    (heq : (Finset.univ.filter (fun v => Odd (G.degree v))).card = 2 * L.length) :
    let ends := L.flatMap (fun p => [p.start, p.stop])
    ends.Nodup ∧ ends.toFinset = Finset.univ.filter (fun v => Odd (G.degree v)) := by
  let ends := L.flatMap (fun p => [p.start, p.stop])
  have size : ends.length = 2 * L.length := by simp [ends, List.length_flatMap, Nat.mul_comm]
  have eq := Finset.eq_of_subset_of_card_le (odd_subset_ends h)
    (ends.toFinset_card_le.trans (size.trans heq.symm).le)
  refine ⟨?_, eq.symm⟩
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change ends.toFinset.card = ends.length
  rw [← eq, size, heq]

private def hubGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | some a, none | none, some a => a ∈ S
    | some a, some b => G.Adj a b
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) <;> first | exact id | exact G.loopless.irrefl _⟩

private def hubIn (G : SimpleGraph V) (S : Finset V) : G →g hubGraph G S where
  toFun := some
  map_rel' := id

private theorem hub_connected {S : Finset V} (h : G.Connected) (hs : S.Nonempty) :
    (hubGraph G S).Connected := by
  obtain ⟨a, ha⟩ := hs
  apply ((hubGraph G S).connected_iff_exists_forall_reachable).mpr
  refine ⟨some a, ?_⟩; rintro (_ | b)
  · exact (show (hubGraph G S).Adj (some a) none from ha).reachable
  · exact (h a b).map (hubIn G S)

private theorem hub_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (hubGraph G S).Adj] :
    (hubGraph G S).degree none = S.card ∧ ∀ a, (hubGraph G S).degree (some a) =
      G.degree a + if a ∈ S then 1 else 0 := by
  classical
  let H := hubGraph G S
  have apex : H.neighborFinset none = S.image some := by
    ext x; rw [mem_neighborFinset]; cases x <;> simp [H, hubGraph]
  constructor
  · rw [← card_neighborFinset_eq_degree, apex,
      Finset.card_image_of_injective _ (Option.some_injective V)]
  · intro a
    have nbr : H.neighborFinset (some a) = (G.neighborFinset a).image some ∪
        (if a ∈ S then {none} else ∅) := by
      ext x; rw [mem_neighborFinset]; cases x <;> by_cases ha : a ∈ S <;>
        simp [mem_neighborFinset, H, hubGraph, ha]
    rw [← card_neighborFinset_eq_degree, nbr]
    have hn : none ∉ (G.neighborFinset a).image some := by simp
    split_ifs <;> simp [Finset.card_image_of_injective _ (Option.some_injective V), hn]

-- When scanning back from the hub, the front piece is unfinished precisely when
-- the current vertex is an original vertex. All later pieces are complete.
private def Front (G : SimpleGraph V) : Option V → Type _
  | none => PUnit
  | some a => Σ b, G.Walk a b

private def frontEdges {a : Option V} : Front G a → List (Sym2 V) :=
  match a with
  | none => fun _ => []
  | some _ => fun p => p.2.edges

private theorem cut_hub [DecidableEq V] {S : Finset V} {a b : Option V}
    (p : (hubGraph G S).Walk a b) (hb : b = none) :
    ∃ (f : Front G a) (L : List G.TrailPiece),
      p.edges.filter (fun e => decide (none ∉ e)) =
        ((frontEdges f) ++ L.flatMap (fun q => q.walk.edges)).map (Sym2.map some) ∧
      p.edges.countP (none ∈ ·) = 2 * L.length + (if a.isSome then 1 else 0) := by
  induction p with
  | nil => subst hb; exact ⟨PUnit.unit, [], rfl, rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨f, L, hedge, hcount⟩ := ih hb
    cases a with
    | none => cases b with
      | none => exact False.elim hab
      | some b =>
        refine ⟨PUnit.unit, ⟨b, f.1, f.2⟩ :: L, ?_, ?_⟩
        · simpa [Walk.edges_cons, Sym2.mem_iff, frontEdges] using hedge
        · simp_all [Walk.edges_cons, Sym2.mem_iff]; omega
    | some a => cases b with
      | none =>
        refine ⟨⟨a, .nil⟩, L, ?_, ?_⟩
        · simpa [Walk.edges_cons, Sym2.mem_iff, frontEdges] using hedge
        · simp_all [Walk.edges_cons, Sym2.mem_iff]
      | some b =>
        have realAdj : G.Adj a b := hab
        refine ⟨⟨f.1, Walk.cons realAdj f.2⟩, L, ?_, ?_⟩
        · simp [Walk.edges_cons, Sym2.mem_iff, frontEdges] at hedge ⊢
          simpa [Walk.edges_cons] using congrArg (List.cons s(some a, some b)) hedge
        · simpa [Walk.edges_cons, List.countP_cons, Sym2.mem_iff] using hcount

private theorem upper_odd [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (hs : (Finset.univ.filter (fun v => Odd (G.degree v))).Nonempty) :
    ∃ L, G.IsTrailPartition L ∧
      L.length ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card / 2 := by
  classical
  let S := Finset.univ.filter (fun v => Odd (G.degree v))
  let H := hubGraph G S
  have hd := hub_degree (G := G) S
  have even : ∀ v, Even (H.degree v) := by
    rintro (_ | a)
    · rw [hd.1]; exact G.even_card_odd_degree_vertices
    · rw [hd.2]; by_cases ha : Odd (G.degree a)
      · simp [S, ha]
      · simpa [S, ha] using Nat.not_odd_iff_even.mp ha
  obtain ⟨u, p, hp⟩ := (hub_connected hG hs).exists_isEulerian even
  obtain ⟨a, ha⟩ := hs
  have hn : none ∈ p.support := hp.mem_support_of_not_isIsolated (fun h => h (some a) ha)
  let c := p.rotate none hn
  have hc : c.IsEulerian := (hp.isTrail.rotate hn).isEulerian_of_forall_mem
    (fun e he => (p.rotate_edges none hn).mem_iff.mpr (hp.mem_edges_iff.mpr he))
  obtain ⟨f, P, hedge, hcount⟩ := cut_hub c rfl
  let E := P.flatMap (fun q => q.walk.edges)
  change c.edges.filter _ = ([] ++ E).map _ at hedge
  rw [List.nil_append] at hedge
  have nd : E.Nodup := List.Nodup.of_map (Sym2.map some) (hedge ▸ hc.isTrail.edges_nodup.filter _)
  have cov (e : Sym2 V) (he : e ∈ G.edgeSet) : e ∈ E := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have lift : s(some a, some b) ∈ c.edges := hc.mem_edges_iff.mpr (show G.Adj a b from he)
      have mem : s(some a, some b) ∈ c.edges.filter (fun e => decide (none ∉ e)) := by
        simp [lift, Sym2.mem_iff]
      rw [hedge] at mem
      obtain ⟨e, ie, ee⟩ := List.mem_map.mp mem
      have : e = s(a, b) := Sym2.map.injective (Option.some_injective V) ee
      exact this ▸ ie
  let L := P.filter (fun q => !q.walk.edges.isEmpty)
  have flat (Q : List G.TrailPiece) :
      (Q.filter (fun q => !q.walk.edges.isEmpty)).flatMap (fun q => q.walk.edges) =
        Q.flatMap (fun q => q.walk.edges) := by
    induction Q with
    | nil => rfl
    | cons q Q ih => by_cases he : q.walk.edges = [] <;> simp [he, ih]
  refine ⟨L, ⟨?_, (flat P).symm ▸ nd, fun e he => (flat P).symm ▸ cov e he⟩, ?_⟩
  · intro q hq; simpa using (List.mem_filter.mp hq).2
  · have eq := hc.countP_edges_eq_degree none
    rw [hd.1] at eq
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] at hcount
    have hl : L.length ≤ P.length := List.length_filter_le _ _
    change L.length ≤ S.card / 2; omega

/-- **An edgeless graph needs zero trails.** There is no connectivity or nonemptiness
requirement on the vertex set. The empty family partitions the empty edge set.

Source: Cashman et al., [§3.2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4), for the
edge partition problem. The zero-edge convention for nonempty trails is made explicit here. -/
theorem isLeast_trailPartition_edgeless (h : G.edgeSet = ∅) :
    IsLeast {n : ℕ | ∃ L, G.IsTrailPartition L ∧ L.length = n} 0 := by
  refine ⟨⟨[], ⟨by simp, by simp, ?_⟩, rfl⟩, fun _ _ => Nat.zero_le _⟩
  simp [h]

/-- **Minimum edge partition into trails.** In a finite connected simple graph with at
least one edge and `2k` odd-degree vertices, the least number of nonempty trails covering
each edge exactly once is `max 1 k`. Trails may revisit vertices. The least-element
statement gives both an attaining partition and the bound on every competing partition.

Source: Cashman, de Felice and Kissinger, [§3.2, Theorem 2, p. 4](https://arxiv.org/pdf/2508.18375v1#page=4),
for the connected graph formula. -/
theorem Connected.isLeast_trailPartition [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (he : G.edgeSet.Nonempty) :
    IsLeast {n : ℕ | ∃ L, G.IsTrailPartition L ∧ L.length = n}
      (max 1 ((Finset.univ.filter (fun v => Odd (G.degree v))).card / 2)) := by
  classical
  let S := Finset.univ.filter (fun v => Odd (G.degree v))
  have lower (L) (hL : G.IsTrailPartition L) : max 1 (S.card / 2) ≤ L.length := by
    have odd := hL.card_odd_le; change S.card ≤ 2 * L.length at odd
    obtain ⟨e, hem⟩ := he
    have pos : L ≠ [] := by rintro rfl; simpa using hL.2.2 e hem
    have := List.length_pos_iff.mpr pos; omega
  refine ⟨?_, ?_⟩
  · by_cases hs : S.Nonempty
    · obtain ⟨L, hL, hl⟩ := upper_odd hG hs
      exact ⟨L, hL, le_antisymm (hl.trans (le_max_right _ _)) (lower L hL)⟩
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
      have even (v : V) : Even (G.degree v) := by
        apply Nat.not_odd_iff_even.mp
        intro odd; exact hs ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, odd⟩⟩
      obtain ⟨a, c, hc⟩ := hG.exists_isEulerian even
      let p : G.TrailPiece := ⟨a, a, c⟩
      have nonempty : c.edges ≠ [] := by
        obtain ⟨e, he⟩ := he
        have mem := hc.mem_edges_iff.mpr he; intro eq; simp [eq] at mem
      refine ⟨[p], ⟨by simpa [p] using nonempty, by simpa [p] using hc.isTrail.edges_nodup,
        fun e he => by simpa [p] using hc.mem_edges_iff.mpr he⟩, ?_⟩
      change 1 = max 1 (S.card / 2); simp [empty]
  · rintro n ⟨L, hL, rfl⟩; exact lower L hL

end SimpleGraph
