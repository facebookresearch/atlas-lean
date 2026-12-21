/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.GallaiEdmonds
public import MathlibExt.Combinatorics.SimpleGraph.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Exposing any chosen vertex and expanding a contracted matching

The parity argument for connectedness uses the same component twice, exposing first a vertex
in that component and then one outside it. To expand a matching, only the matched neighbor of
the contracted vertex matters; other edges need not lift through the chosen representative.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph GallaiEdmonds

variable {V : Type*} {G : SimpleGraph V}

private theorem matching_on_iff (S : Set V) :
    (∃ P : (G.induce S).Subgraph, P.IsPerfectMatching) ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S := by
  let f := (Embedding.induce (G := G) S).toHom
  constructor
  · rintro ⟨P, hp⟩
    refine ⟨P.map f, hp.1.map f Subtype.val_injective, ?_⟩
    rw [Subgraph.map_verts, hp.2.verts_eq_univ]; exact Set.image_univ.trans Subtype.range_coe
  · rintro ⟨M, hm, hs⟩
    refine ⟨M.comap f, Subgraph.isPerfectMatching_iff.mpr ?_⟩
    intro x
    obtain ⟨y, hxy, hu⟩ := hm (show (x : V) ∈ M.verts by rw [hs]; exact x.property)
    refine ⟨⟨y, hs ▸ hxy.snd_mem⟩, ?_, ?_⟩
    · exact ⟨M.adj_sub hxy, hxy⟩
    · intro z hz; exact Subtype.ext (hu _ hz.2)

/-- **Exposing a prescribed vertex.** A graph is factor-critical exactly when, for every vertex
$v$, it admits a matching that covers all vertices except $v$.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, Definition 2, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2).
Chekuri also requires that the graph itself have no perfect matching, which follows for a
nonempty finite graph by odd order. Here factor-criticality uses only the deletion condition;
the equivalence holds without finiteness and both conditions are vacuous on the empty graph. -/
theorem factorCritical_iff_exposes_every_vertex : IsFactorCritical G ↔
    ∀ v : V, ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ := by
  unfold IsFactorCritical; simp_rw [matching_on_iff]

/-- **Size of a near-perfect matching.** On $2k+1$ vertices a matching has $k$ edges if and
only if it misses exactly one vertex.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, Definition 2 and Theorem 3, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2),
for near-perfect matchings in the factor-critical case; the counting equivalence applies to
any matching of an odd-order graph. -/
theorem nearPerfect_iff_single_missed [Finite V] {k : ℕ} (hV : Nat.card V = 2 * k + 1)
    {M : G.Subgraph} (hm : M.IsMatching) : M.edgeSet.ncard = k ↔ ∃! v, v ∉ M.verts := by
  have h := matching_exposed_add G hm
  constructor
  · intro hk
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (show M.vertsᶜ.ncard = 1 by omega)
    change ∃! v, v ∈ M.vertsᶜ
    rw [hv]; exact ⟨v, rfl, fun _ h ↦ h⟩
  · rintro ⟨v, hv, hu⟩
    have eq : M.vertsᶜ = {v} := Set.ext fun x ↦ ⟨fun hx ↦ hu x hx, fun e ↦ e ▸ hv⟩
    rw [eq, Set.ncard_singleton] at h; omega

/-- **Factor-critical graphs are connected and have odd order.** If a nonempty finite graph
has a perfect matching after deletion of each individual vertex, its order is odd and all its
vertices belong to one connected component.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, after Definition 2, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2). -/
theorem factorCritical_connected_odd [Finite V] [Nonempty V] (hG : IsFactorCritical G) :
    G.Connected ∧ Odd (Nat.card V) := by
  refine ⟨{ preconnected := ?_, nonempty := inferInstance }, hG.odd_card⟩
  intro x y
  classical
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  by_contra hn
  have hy : y ∉ C.supp := fun eq ↦ hn (ConnectedComponent.exact eq.symm)
  have parity (v : V) : Even (C.supp \ {v}).ncard := by
    obtain ⟨M, hm, he⟩ := factorCritical_iff_exposes_every_vertex.mp hG v
    have count := matching_verts_ncard_eq G (hm.induce_connectedComponent C)
    rw [Subgraph.induce_verts, he] at count
    have seteq : ({v}ᶜ : Set V) ∩ C.supp = C.supp \ {v} := Set.inter_comm ..
    rw [seteq, two_mul] at count
    exact ⟨_, count⟩
  obtain ⟨i, hi⟩ := parity x
  obtain ⟨j, hj⟩ := parity y
  rw [Set.sdiff_singleton_eq_self hy] at hj
  have := Set.ncard_sdiff_singleton_add_one hx
  omega

-- Pair consecutive vertices on a simple path: take its first edge, skip the second and recurse.
private theorem pair_path {u v : V} (p : G.Walk u v) (hp : p.IsPath) (ho : Odd p.length) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {x | x ∈ p.support} := by
  cases p with
  | nil => simp at ho
  | @cons u w v h q =>
    cases q with
    | nil =>
      exact ⟨G.subgraphOfAdj h, .subgraphOfAdj h, by ext; simp [subgraphOfAdj_verts]⟩
    | @cons w z v h' t =>
      have ht : Odd t.length := by
        obtain ⟨k, hk⟩ := ho; simp only [Walk.length_cons] at hk
        exact ⟨k - 1, by omega⟩
      obtain ⟨N, hm, he⟩ := pair_path t hp.of_cons.of_cons ht
      have hfree := (Walk.cons_isPath_iff h _).mp hp
      have hfree' := (Walk.cons_isPath_iff h' t).mp hp.of_cons
      have dis : Disjoint (G.subgraphOfAdj h).support N.support := by
        rw [support_subgraphOfAdj, Set.disjoint_left]; intro x hx hn
        have hin := N.support_subset_verts hn
        rw [he] at hin
        rcases (Set.mem_insert_iff.mp hx) with rfl | rfl
        · exact hfree.2 (List.mem_cons_of_mem _ hin)
        · exact hfree'.2 hin
      refine ⟨G.subgraphOfAdj h ⊔ N, (Subgraph.IsMatching.subgraphOfAdj h).sup hm dis, ?_⟩
      ext x; simp [subgraphOfAdj_verts, he, or_assoc]

/-- **Odd Hamiltonian graphs are factor-critical.** An odd-order graph with a Hamiltonian
cycle has, for every prescribed vertex, a matching exposing only that vertex. The one-vertex
graph is included by convention.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, after Definition 2, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2),
for the odd-cycle and clique examples; the Hamiltonian version allows extra edges. -/
theorem factorCritical_of_odd_hamiltonian [Fintype V] [DecidableEq V] (hg : G.IsHamiltonian)
    (ho : Odd (Nat.card V)) :
    IsFactorCritical G := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h => exact isFactorCritical_of_subsingleton G
  | inr h =>
    apply factorCritical_iff_exposes_every_vertex.mpr
    intro v
    obtain ⟨c, hc⟩ := hg.exists_isHamiltonianCycle v
    let p := c.dropLast
    have hp := hc.isHamiltonian_dropLast
    have hmem : ∀ x, x ∈ p.support := hp.isPath.isHamiltonian_iff.mp hp
    have hlen : p.length + 1 = Fintype.card V := hp.length_add_one_eq
    have hn : ¬p.Nil := by
      have h3 := hc.isCycle.three_le_length
      change ¬c.dropLast.Nil
      rw [← Walk.length_eq_zero_iff, Walk.length_dropLast]; omega
    have hodd : Odd p.tail.length := by
      rw [Walk.length_tail]
      rw [Nat.card_eq_fintype_card] at ho
      obtain ⟨k, hk⟩ := ho
      have hpos := Walk.length_eq_zero_iff.not.mpr hn
      refine ⟨k - 1, ?_⟩; omega
    obtain ⟨M, hm, he⟩ := pair_path p.tail hp.isPath.tail hodd
    refine ⟨M, hm, he.trans ?_⟩
    have hcons := Walk.cons_support_tail hn
    have nodup := hp.isPath.support_nodup
    rw [← hcons] at nodup
    ext x; change x ∈ p.tail.support ↔ x ≠ v
    constructor
    · rintro hx rfl; exact (List.nodup_cons.mp nodup).1 hx
    · intro hx; have mem := hmem x; rw [← hcons] at mem
      exact (List.mem_cons.mp mem).resolve_left hx

/-- **Odd cycles and odd cliques are factor-critical.** Deleting any prescribed vertex of the
cycle or the complete graph on $2k+1$ vertices leaves a perfect matching for $k\ge1$. The
singleton case $k=0$ is included separately: deleting its vertex leaves the empty graph.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, after Definition 2, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2). -/
theorem factorCritical_odd_cycle_and_clique (k : ℕ) :
    IsFactorCritical (cycleGraph (2 * k + 1)) ∧
    IsFactorCritical (completeGraph (Fin (2 * k + 1))) := by
  cases k with
  | zero =>
    change IsFactorCritical (cycleGraph 1) ∧ IsFactorCritical (completeGraph (Fin 1))
    exact ⟨isFactorCritical_of_subsingleton _, isFactorCritical_of_subsingleton _⟩
  | succ n =>
    have ho : Odd (Nat.card (Fin (2 * (n + 1) + 1))) := by simp
    have hn : 3 ≤ 2 * (n + 1) + 1 := by omega
    exact ⟨factorCritical_of_odd_hamiltonian (isHamiltonian_cycleGraph hn) ho,
      factorCritical_of_odd_hamiltonian (isHamiltonian_top (by simp)) ho⟩

/-- **Exposing any vertex of an odd circuit.** In a finite simple graph, the edges of an odd
cycle form a factor-critical graph: deleting any cycle vertex leaves a perfect matching of the
remaining cycle vertices. The subgraph induced by all vertices of the original cycle is also
factor-critical, even when the cycle has chords.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.5, p. 455](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7), for the cycle matching with a prescribed
exposed vertex; the induced graph keeps the same matching. -/
theorem factorCritical_of_odd_circuit [Finite V] {v : V} (c : G.Walk v v) (hc : c.IsCycle)
    (ho : Odd c.length) : IsFactorCritical c.toSubgraph.coe ∧
      IsFactorCritical (G.induce c.toSubgraph.verts) := by
  classical
  let _ := Fintype.ofFinite c.toSubgraph.verts
  let p := c.mapToSubgraph
  have mapped : p.map c.toSubgraph.hom = c := c.map_mapToSubgraph_hom
  have cyc : p.IsCycle := Walk.IsCycle.of_map (mapped.symm ▸ hc)
  have ham : p.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨cyc, fun x ↦ by
      have hx := (c.mem_verts_toSubgraph.mp x.property)
      have hs := congrArg Walk.support mapped
      rw [Walk.support_map] at hs
      have mem : (x : V) ∈ p.support.map c.toSubgraph.hom := hs.symm ▸ hx
      obtain ⟨y, hy, he⟩ := List.mem_map.mp mem
      exact (Subtype.ext he : y = x) ▸ hy⟩
  have plen := congrArg Walk.length mapped
  rw [Walk.length_map] at plen
  have odd : Odd (Nat.card c.toSubgraph.verts) := by
    rw [Nat.card_eq_fintype_card, ← ham.length_eq, plen]; exact ho
  have inside := factorCritical_of_odd_hamiltonian ham.isHamiltonian odd
  refine ⟨inside, factorCritical_of_odd_hamiltonian (ham.isHamiltonian.mono ?_) odd⟩
  exact fun _ _ h ↦ c.toSubgraph.adj_sub h

-- Only edges of K must lift through the same representative, not the entire contracted graph.
private theorem transportMatching {W : Type*} {H : SimpleGraph W} (K : H.Subgraph)
    (hK : K.IsMatching) (f : W → V) (hinj : Function.Injective f)
    (adj : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y)) :
    ∃ O : G.Subgraph, O.IsMatching ∧ O.verts = f '' K.verts ∧
      O.edgeSet = Sym2.map f '' K.edgeSet := by
  let K' : K.spanningCoe.Subgraph := { K with adj_sub := fun h ↦ h }
  let g : K.spanningCoe →g G := ⟨f, @adj⟩
  exact ⟨K'.map g, (show K'.IsMatching from hK).map g hinj, rfl, Subgraph.edgeSet_map g K'⟩

/-- **Lifting a matching through a factor-critical set.** In a finite simple graph let $S$ be a
nonempty vertex set inducing a factor-critical graph. Every matching $K$ after shrinking $S$
lifts to a matching in the original graph with $|K|+\lfloor|S|/2\rfloor$ edges. A vertex $b$ of
$S$ represents the contraction vertex on the lifted edges of $K$. The internal matching covers
exactly $S$ except for $b$. If $K$ matches the contraction vertex to $x$, then $b$ is adjacent
to $x$ in the original graph; if $K$ misses the contraction vertex, $b$ can be prescribed.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.14, p. 458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=10), for lifting through an odd cycle.
The formulation here extends it to nonempty factor-critical vertex sets. -/
theorem lift_matching_of_factorCritical [Finite V] (S : Set V) (preferred : S)
    (hS : IsFactorCritical (G.induce S)) (K : (G.contractOutside Sᶜ).Subgraph) (hK : K.IsMatching) :
    ∃ (b : S) (O I : G.Subgraph),
      let f := Option.elim' (b : V) (Subtype.val : ↥(Sᶜ : Set V) → V)
      (none ∉ K.verts → b = preferred) ∧ O.IsMatching ∧ O.verts = f '' K.verts ∧
      O.edgeSet = Sym2.map f '' K.edgeSet ∧
      I.verts = S \ {(b : V)} ∧ I.IsMatching ∧ (O ⊔ I).IsMatching ∧
      (O ⊔ I).edgeSet.ncard = K.edgeSet.ncard + S.ncard / 2 := by
  classical
  let D := Sᶜ
  have existsRep : ∃ b : S, (none ∉ K.verts → b = preferred) ∧
      ∀ x : D, K.Adj (some x) none → G.Adj x b := by
    by_cases he : ∃ x : D, K.Adj (some x) none
    · obtain ⟨x, hx⟩ := he
      obtain ⟨b, hbin, hxb⟩ := (contractOutside_adj_none G D x).mp (K.adj_sub hx)
      refine ⟨⟨b, by simpa [D] using hbin⟩, fun h ↦ (h hx.snd_mem).elim, ?_⟩
      intro y hy
      obtain rfl := Option.some.inj (hK.eq_of_adj_right hy hx); exact hxb
    · exact ⟨preferred, fun _ ↦ rfl, fun x hx ↦ (he ⟨x, hx⟩).elim⟩
  obtain ⟨b, hfree, hb⟩ := existsRep
  let f : Option D → V := Option.elim' b.val Subtype.val
  have hinj : Function.Injective f := by
    refine Option.injective_iff.mpr ⟨Subtype.val_injective, ?_⟩
    rintro ⟨x, hx⟩
    exact x.property ((show (x : V) = b from hx).symm ▸ b.property)
  have adj {x y : Option D} (h : K.Adj x y) : G.Adj (f x) (f y) := by
    cases x <;> cases y
    · exact ((K.adj_sub h).ne rfl).elim
    · exact (hb _ h.symm).symm
    · exact hb _ h
    · exact (contractOutside_adj_some ..).mp (K.adj_sub h)
  obtain ⟨O, ho, hvO, heO⟩ := transportMatching K hK f hinj @adj
  obtain ⟨J, hmJ, hvJ⟩ := factorCritical_iff_exposes_every_vertex.mp hS b
  let g := (Embedding.induce (G := G) S).toHom
  let I := J.map g
  have hi : I.IsMatching := hmJ.map g Subtype.val_injective
  have hvI : I.verts = S \ {(b : V)} := by
    rw [Subgraph.map_verts, hvJ]
    change Subtype.val '' ({b}ᶜ : Set S) = _
    rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, Set.image_singleton,
      Subtype.range_coe_subtype]; rfl
  have dis : Disjoint O.verts I.verts := by
    rw [hvO, hvI, Set.disjoint_left]
    rintro _ ⟨(_ | x), _, rfl⟩ h
    · exact h.2 rfl
    · exact x.property h.1
  have hm := ho.sup hi (dis.mono O.support_subset_verts I.support_subset_verts)
  refine ⟨b, O, I, hfree, ho, hvO, heO, hvI, hi, hm, ?_⟩
  have sumverts := matching_verts_ncard_eq G hm
  change (O.verts ∪ I.verts).ncard = _ at sumverts
  rw [Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), hvO,
    Set.ncard_image_of_injective _ hinj, hvI, matching_verts_ncard_eq _ hK] at sumverts
  have rem := Set.ncard_sdiff_singleton_add_one b.property
  have ci := matching_verts_ncard_eq G hi
  rw [hvI] at ci
  omega

/-- **Maximum matchings descend under a tight factor-critical contraction.** In a finite simple
graph let $S$ be a nonempty vertex set inducing a factor-critical graph. Suppose $M$ is a
maximum matching and $K$ is a matching after shrinking $S$, with
$|M|=|K|+\lfloor|S|/2\rfloor$.
Then $K$ is maximum in the contracted graph. No alternating stem is required in this direction.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.14, p. 458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=10), for the forward implication when $S$
is an odd blossom. Here $S$ can be any nonempty factor-critical set and only the sizes of
$M$ and $K$ need to agree up to the stated difference. -/
theorem maximum_of_factorCritical_contraction [Finite V] (S : Set V) (hne : S.Nonempty)
    (hS : IsFactorCritical (G.induce S)) {M : G.Subgraph} (hM : IsMaximumMatching G M)
    {K : (G.contractOutside Sᶜ).Subgraph} (hK : K.IsMatching)
    (hsize : M.edgeSet.ncard = K.edgeSet.ncard + S.ncard / 2) :
    IsMaximumMatching (G.contractOutside Sᶜ) K := by
  refine ⟨hK, ?_⟩
  intro K' hK'
  obtain ⟨_, O, I, _, _, _, _, _, _, hmat, hcount⟩ :=
    lift_matching_of_factorCritical S hne.to_subtype.some hS K' hK'
  have := hM.le_ncard hmat
  omega

/-- **Factor-criticality lifts across a contraction.** Let $S$ be a nonempty vertex set in a
finite simple graph. If $S$ induces a factor-critical graph and shrinking $S$ produces a
factor-critical graph, then the original graph is factor-critical.

Source: C. Chekuri, *Edmonds–Gallai Decomposition and Factor-Critical Graphs*,
[§1, Proposition 4, p. 2](https://courses.engr.illinois.edu/cs598csc/sp2010/Lectures/Lecture8.pdf#page=2),
for an odd cycle. Here the contracted set may be any nonempty factor-critical induced graph. -/
theorem factorCritical_of_contraction [Finite V] (S : Set V) (hne : S.Nonempty)
    (hS : IsFactorCritical (G.induce S)) (hg : IsFactorCritical (G.contractOutside Sᶜ)) :
    IsFactorCritical G := by
  classical
  apply factorCritical_iff_exposes_every_vertex.mpr
  intro v
  let D := Sᶜ
  let q := collapseOutside D v
  obtain ⟨K, hK, hvK⟩ := factorCritical_iff_exposes_every_vertex.mp hg q
  let prefer : S := if h : v ∈ S then ⟨v, h⟩ else hne.to_subtype.some
  obtain ⟨b, O, I, hfree, _, hvO, _, hvI, _, hm, _⟩ :=
    lift_matching_of_factorCritical S prefer hS K hK
  refine ⟨O ⊔ I, hm, ?_⟩
  change O.verts ∪ I.verts = {v}ᶜ
  rw [hvO, hvI, hvK]
  by_cases hin : v ∈ S
  · have hq : q = none := collapseOutside_of_notMem _ (by simpa [D] using hin)
    have hbn : (b : V) = v := by
      rw [hfree (by simp [hvK, hq])]; simp [prefer, hin]
    rw [hq]
    ext x
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · cases i with
        | none => exact (hi rfl).elim
        | some z =>
          change (z : V) ≠ v
          exact fun e ↦ z.property (e.symm ▸ hin)
      · simpa [hbn] using h.2
    · intro hx; by_cases hxs : x ∈ S
      · exact .inr ⟨hxs, by simpa [hbn] using hx⟩
      · exact .inl ⟨some ⟨x, hxs⟩, by simp, rfl⟩
  · have hq : q = some ⟨v, hin⟩ := collapseOutside_of_mem D hin
    rw [hq]
    ext x
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · cases i with
        | none => exact fun e ↦ hin ((Set.mem_singleton_iff.mp e) ▸ b.property)
        | some z => exact fun e ↦ hi (congrArg some (Subtype.ext (Set.mem_singleton_iff.mp e)))
      · exact fun e ↦ hin ((Set.mem_singleton_iff.mp e) ▸ h.1)
    · intro hx; by_cases hxs : x ∈ S
      · by_cases he : x = (b : V)
        · exact .inl ⟨none, by simp, he.symm⟩
        · exact .inr ⟨hxs, he⟩
      · refine .inl ⟨some ⟨x, hxs⟩, ?_, rfl⟩
        exact fun e ↦ hx (congrArg Subtype.val (Option.some.inj e))

end MathlibExt.Combinatorics.Matching
