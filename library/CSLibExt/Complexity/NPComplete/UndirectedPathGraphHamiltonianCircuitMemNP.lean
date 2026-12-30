/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitDefs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
public import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS belongs to NP

A certificate for an instance `(n, E)` is a triple `(R, Q, V)`. The check `check` asks that

* `3 ≤ n`, and the edge list is simple: its entries are distinct, each joins two distinct numbers
  below `n`, and none is the reversal of another. This is the parent's well-formedness except for
  `0 < n`;
* `R` consists of `m ≥ 1` node records `(w, d, p)` of a host tree, with strictly increasing nodes
  `w` below `m`, so each node `0, …, m - 1` has one; the record `(w, d, p)` of each node `w ≠ 0`
  names a parent `p` whose own record has a depth below `d`. Joining each node `w ≠ 0` to its
  parent gives a tree (`isTree_of_parent`);
* `Q` consists of `n` path records `(v, L)`, with strictly increasing vertices `v` below `n`: `L`
  lists distinct nodes below `m`, each joined in the tree to the next, so they are the nodes of a
  path; and two distinct vertices are adjacent exactly when their lists share a node;
* the circuit `V` lists `n` distinct vertices below `n`, and each entry is joined to the next and
  the last to the first.

The definition `DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph` allows host trees of any
size, so the certificate needs a small one: by `exists_small_host`, an undirected path graph on
`n ≥ 1` vertices has a host tree with at most `4 n` nodes. A leaf that ends no path lies on no
path and can be deleted; a node of degree two that ends no path can be contracted into a
neighbour, since every path through it passes through both of its neighbours. When neither
applies, every node other than the at most `2 n` ends of the paths has degree at least three,
and the degree sum `2 (k - 1)` of a tree with `k` nodes gives `k ≤ 4 n - 2`. A yes-instance has
at most `2 |E|` vertices, since every vertex lies on an edge of the circuit, so the binary vertex
count does not make the certificate long.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed feasible instance has a passing certificate whose length is at most a cubic
  polynomial in the number of edges.
* `polyRaw_check`: the check is a raw polynomial-time map
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) of the instance and the certificate.
* `undirectedPathGraphHamiltonianCircuit_mem_NP`: HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS
  belongs to NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The tests `recOkRaw` and `pathOkRaw` compute `recOk` and `pathOk`, and `rowRaw` computes `cellOk`
against every path record, all on raw bit strings with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. The proof here does not use them; they serve other
proofs about undirected path graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (length_encode_list_le length_encode_prod)
open HamiltonianCircuitClawFree (Bits Edges adjacent adjacent_eq linked linked_iff polyAdjacent
  vertices_le)

-- `NRec`, `PRec`, `recOk`, `treeAdj`, `pathOk`, `meets`, `cellOk`, `meetsRaw`, `recOkRaw`,
-- `pathOkRaw`, `rowRaw`, `exists_small_host`, `isTree_of_parent`, `keys_of_ascending`,
-- `isChain_of_zip`, `zip_of_isChain`, `length_encode_nrec_le`, `ascRaw_eq`, `recOkRaw_eq`,
-- `pathOkRaw_eq`, `rowRaw_eq`, `meetsRaw_eq`, `decode_nrecSentinel`, `decode_precSentinel`,
-- `polyRecOk`, `polyPathOk` and `polyRow` are public, without pages, for reuse in other proofs
-- about undirected path graphs.

/-! ### Small host trees -/

section SmallHosts

open SimpleGraph

variable {n : ℕ}

/-- `G` is the intersection graph of the vertex sets `S v` of paths in a tree on `V`. -/
private def PathRep (G : SimpleGraph (Fin n)) (V : Type) : Prop :=
  ∃ T : SimpleGraph V, T.IsTree ∧ ∃ S : Fin n → Set V,
    (∀ v, ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ ∀ w, w ∈ p.support ↔ w ∈ S v) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty)

/-- A representation moves along a bijection of the tree's vertices. -/
private theorem PathRep.of_equiv {G : SimpleGraph (Fin n)} {V W : Type} (e : V ≃ W)
    (h : PathRep G V) : PathRep G W := by
  obtain ⟨T, hT, S, hp, hG⟩ := h
  let f : T ≃g T.map e.toEmbedding := Iso.map e T
  refine ⟨T.map e.toEmbedding, f.isTree_iff.1 hT, fun v => e '' S v, fun v => ?_,
    fun u v huv => ?_⟩
  · obtain ⟨a, b, p, hpp, hmem⟩ := hp v
    refine ⟨f a, f b, p.map f.toHom, hpp.map f.injective, fun w => ?_⟩
    rw [Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w', (hmem w').1 hw', rfl⟩
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w', (hmem w').2 hw', rfl⟩
  · rw [hG u v huv, ← Set.image_inter e.injective, Set.image_nonempty]

/-- A vertex of a path other than its ends sits between two distinct neighbours on it. -/
private theorem interior {V : Type} {T : SimpleGraph V} {a b x : V} {p : T.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    ∃ s t c d, p.support = s ++ c :: x :: d :: t ∧ T.Adj c x ∧ T.Adj x d ∧ c ≠ d ∧
      x ∉ s ∧ x ∉ t := by
  obtain ⟨s₀, t₀, h⟩ := List.append_of_mem hx
  have hs₀ : s₀ ≠ [] := by
    rintro rfl
    have := p.head_support
    simp only [h, List.nil_append, List.head_cons] at this
    exact ha this
  have ht₀ : t₀ ≠ [] := by
    rintro rfl
    have := p.getLast_support
    simp only [h, List.getLast_append_singleton] at this
    exact hb this
  obtain ⟨s, c, rfl⟩ : ∃ s c, s₀ = s ++ [c] :=
    ⟨_, _, (List.dropLast_append_getLast hs₀).symm⟩
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil ht₀
  have hchain := p.isChain_adj_support
  have hnd := hp.support_nodup
  rw [h] at hchain hnd
  rw [show s ++ [c] ++ x :: d :: t = s ++ c :: x :: d :: t by simp] at h hchain hnd
  refine ⟨s, t, c, d, h, ?_, ?_, ?_⟩
  · have := (List.isChain_append.1 hchain).2.1
    exact (List.isChain_cons_cons.1 this).1
  · have := (List.isChain_append.1 hchain).2.1
    exact (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 this).2).1
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
  grind

variable {V : Type}

/-- A vertex with two distinct neighbours has degree at least two. -/
private theorem two_le_degree [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {c d x : V} (hc : T.Adj c x) (hd : T.Adj x d) (hcd : c ≠ d) : 2 ≤ T.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hcd]
  refine Finset.card_le_card fun w hw => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rw [mem_neighborFinset]
  rcases hw with rfl | rfl
  · exact hc.symm
  · exact hd

/-- Deleting a leaf that lies on no path. -/
private theorem shrink_leaf [Fintype V] {G : SimpleGraph (Fin n)} {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {S : Fin n → Set V}
    (hp : ∀ v, ∃ (a b : V) (p : T.Walk a b), p.IsPath ∧ ∀ w, w ∈ p.support ↔ w ∈ S v)
    (hG : ∀ u v, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty))
    {x : V} (hx : T.degree x = 1) (hS : ∀ v, x ∉ S v) : PathRep G ↥({x}ᶜ : Set V) := by
  refine ⟨T.induce {x}ᶜ, ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx,
    hT.isAcyclic.induce _⟩, fun v => Subtype.val ⁻¹' S v, fun v => ?_, fun u v huv => ?_⟩
  · obtain ⟨a, b, p, hpp, hmem⟩ := hp v
    have hw : ∀ w ∈ p.support, w ∈ ({x}ᶜ : Set V) := fun w hw' hwx =>
      hS v ((Set.mem_singleton_iff.1 hwx) ▸ (hmem w).1 hw')
    refine ⟨_, _, p.induce _ hw, ?_, fun w => ?_⟩
    · rw [Walk.isPath_def, Walk.support_induce, List.nodup_attachWith]
      exact hpp.support_nodup
    · rw [Walk.support_induce, List.mem_attachWith]
      exact hmem w
  · rw [hG u v huv]
    constructor
    · rintro ⟨w, hu, hv⟩
      have hwx : w ∈ ({x}ᶜ : Set V) := fun h => hS u ((Set.mem_singleton_iff.1 h) ▸ hu)
      exact ⟨⟨w, hwx⟩, hu, hv⟩
    · rintro ⟨w, hu, hv⟩
      exact ⟨w.val, hu, hv⟩

/-- Contracting a vertex `x` of degree two, with neighbours `y` and `z`, that is an end of no
path. -/
private theorem shrink_two [Fintype V] [DecidableEq V] {G : SimpleGraph (Fin n)} {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {S : Fin n → Set V} {a b : Fin n → V}
    (p : ∀ v, T.Walk (a v) (b v)) (hpath : ∀ v, (p v).IsPath)
    (hmem : ∀ v w, w ∈ (p v).support ↔ w ∈ S v)
    (hG : ∀ u v, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty))
    {x y z : V} (hxa : ∀ v, x ≠ a v) (hxb : ∀ v, x ≠ b v) (hyz : y ≠ z)
    (hnb : T.neighborFinset x = {y, z}) : PathRep G ↥({x}ᶜ : Set V) := by
  have hxy : T.Adj x y := (mem_neighborFinset _ _ _).1 (by rw [hnb]; simp)
  have hxz : T.Adj x z := (mem_neighborFinset _ _ _).1 (by rw [hnb]; simp)
  have hnb' : ∀ w, T.Adj x w → w = y ∨ w = z := fun w hw => by
    have := (mem_neighborFinset _ _ _).2 hw
    rw [hnb] at this
    simpa using this
  let y' : ↥({x}ᶜ : Set V) := ⟨y, hxy.ne.symm⟩
  let z' : ↥({x}ᶜ : Set V) := ⟨z, hxz.ne.symm⟩
  let T' : SimpleGraph ↥({x}ᶜ : Set V) := T.induce {x}ᶜ ⊔ edge y' z'
  have hyz' : y' ≠ z' := fun h => hyz (congrArg Subtype.val h)
  have hedge : ∀ c d : V, (c = y ∧ d = z ∨ c = z ∧ d = y) → ∀ (hc : c ∈ ({x}ᶜ : Set V))
      (hd : d ∈ ({x}ᶜ : Set V)), T'.Adj ⟨c, hc⟩ ⟨d, hd⟩ := by
    rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hc hd
    · exact Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hyz'⟩)
    · exact Or.inr ((edge_adj ..).2 ⟨Or.inr ⟨rfl, rfl⟩, hyz'.symm⟩)
  have hind : ∀ (c d : V) (hc : c ∈ ({x}ᶜ : Set V)) (hd : d ∈ ({x}ᶜ : Set V)), T.Adj c d →
      T'.Adj ⟨c, hc⟩ ⟨d, hd⟩ := fun c d hc hd h => Or.inl h
  -- `T'` is a tree.
  have hnr : ¬ (T.induce {x}ᶜ).Reachable y' z' := by
    rintro ⟨q⟩
    let q₁ : T.Walk y z := q.map (Embedding.induce _).toHom
    let q₃ : T.Walk y z := .cons hxy.symm (.cons hxz .nil)
    have hq₃ : q₃.IsPath := by
      rw [Walk.isPath_def]
      simp [q₃, hxy.ne.symm, hyz, hxz.ne]
    have heq : q₁.bypass = q₃ := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path y z).elim ⟨q₁.bypass, q₁.bypass_isPath⟩ ⟨q₃, hq₃⟩)
    have hx₃ : x ∈ q₃.support := by simp [q₃]
    rw [← heq] at hx₃
    have h₁ : x ∈ (q.map (Embedding.induce _).toHom).support :=
      q₁.support_bypass_subset_support hx₃
    rw [Walk.support_map, List.mem_map] at h₁
    obtain ⟨w, -, hw⟩ := h₁
    exact w.2 (Set.mem_singleton_iff.2 hw)
  have hT' : T'.IsTree := by
    have : Nonempty ↥({x}ᶜ : Set V) := ⟨y'⟩
    refine ⟨Connected.mk fun u' w' => ?_, (hT.isAcyclic.induce _).sup_edge_of_not_reachable hnr⟩
    let ψ : V → ↥({x}ᶜ : Set V) := fun w => if h : w = x then y' else ⟨w, h⟩
    have hψx : ψ x = y' := by simp [ψ]
    have hψw : ∀ w (hw : w ≠ x), ψ w = ⟨w, hw⟩ := fun w hw => by simp [ψ, hw]
    have hψ : ∀ w : ↥({x}ᶜ : Set V), ψ w.val = w := fun w => hψw w.val w.2
    have hstep : ∀ c d : V, T.Adj c d → T'.Reachable (ψ c) (ψ d) := by
      intro c d hcd
      by_cases hc : c = x
      · rw [hc] at hcd ⊢
        rw [hψx]
        rcases hnb' d hcd with rfl | rfl
        · rw [hψw _ hxy.ne.symm]
        · rw [hψw _ hxz.ne.symm]
          exact (hedge y d (Or.inl ⟨rfl, rfl⟩) _ _).reachable
      by_cases hd : d = x
      · rw [hd] at hcd ⊢
        rw [hψx]
        rcases hnb' c hcd.symm with rfl | rfl
        · rw [hψw _ hxy.ne.symm]
        · rw [hψw _ hxz.ne.symm]
          exact (hedge c y (Or.inr ⟨rfl, rfl⟩) _ _).reachable
      rw [hψw c hc, hψw d hd]
      exact (hind c d hc hd hcd).reachable
    have hwalk : ∀ (c d : V) (q : T.Walk c d), T'.Reachable (ψ c) (ψ d) := by
      intro c d q
      induction q with
      | nil => rfl
      | cons h _ ih => exact (hstep _ _ h).trans ih
    rw [← hψ u', ← hψ w']
    obtain ⟨q⟩ := hT.connected.preconnected u'.val w'.val
    exact hwalk _ _ q
  -- The new paths.
  have hnew : ∀ v, (∃ (a' b' : ↥({x}ᶜ : Set V)) (q : T'.Walk a' b'), q.IsPath ∧
      ∀ w : ↥({x}ᶜ : Set V), w ∈ q.support ↔ w.val ∈ S v) ∧ (x ∈ S v → y ∈ S v) := by
    intro v
    by_cases hxv : x ∈ (p v).support
    · obtain ⟨s, t, c, d, h, hcx, hxd, hcd, hxs, hxt⟩ :=
        interior (hpath v) hxv (hxa v) (hxb v)
      have hc : c = y ∨ c = z := hnb' c hcx.symm
      have hd : d = y ∨ d = z := hnb' d hxd
      have hcdyz : c = y ∧ d = z ∨ c = z ∧ d = y := by
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hcd
      let l := s ++ c :: d :: t
      have hl : ∀ w ∈ l, w ∈ ({x}ᶜ : Set V) := by
        intro w hw hwx
        rw [Set.mem_singleton_iff] at hwx
        subst hwx
        simp only [l, List.mem_append, List.mem_cons] at hw
        rcases hw with h₁ | rfl | rfl | h₂
        · exact hxs h₁
        · exact hcx.ne rfl
        · exact hxd.ne rfl
        · exact hxt h₂
      have hchain := (p v).isChain_adj_support
      rw [h, show s ++ c :: x :: d :: t = (s ++ [c]) ++ x :: d :: t by simp] at hchain
      obtain ⟨h₁, h₂, -⟩ := List.isChain_append.1 hchain
      have h₃ := (List.isChain_cons_cons.1 h₂).2
      have hl' : l = (s ++ [c]) ++ d :: t := by simp [l]
      have hm₁ : ∀ a ∈ s ++ [c], a ∈ l := fun a ha => by
        rw [hl']
        exact List.mem_append_left _ ha
      have hm₂ : ∀ a ∈ d :: t, a ∈ l := fun a ha => by
        rw [hl']
        exact List.mem_append_right _ ha
      have hchain' : l.IsChain fun a b => ∃ ha hb, T'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        rw [hl']
        refine List.isChain_append.2 ⟨?_, ?_, ?_⟩
        · exact h₁.imp_of_mem_imp fun a b ha hb hab =>
            ⟨hl a (hm₁ a ha), hl b (hm₁ b hb), hind _ _ _ _ hab⟩
        · exact h₃.imp_of_mem_imp fun a b ha hb hab =>
            ⟨hl a (hm₂ a ha), hl b (hm₂ b hb), hind _ _ _ _ hab⟩
        · intro a ha b hb
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
          subst ha hb
          exact ⟨hl c (by simp [l]), hl d (by simp [l]), hedge c d hcdyz _ _⟩
      have hnd : l.Nodup := by
        have := (hpath v).support_nodup
        rw [h] at this
        refine this.sublist ?_
        exact List.Sublist.append_left (List.Sublist.cons_cons c (List.sublist_cons_self x _)) s
      let L := l.attachWith _ hl
      have hLne : L ≠ [] := by simp [L, l]
      have hLchain : L.IsChain T'.Adj := (List.isChain_attachWith hl).2 hchain'
      refine ⟨⟨_, _, Walk.ofSupport L hLne hLchain, ?_, fun w => ?_⟩, fun _ => ?_⟩
      · rw [Walk.isPath_def, Walk.support_ofSupport]
        exact List.nodup_attachWith.2 hnd
      · rw [Walk.support_ofSupport, List.mem_attachWith, ← hmem, h]
        have hw : w.val ≠ x := w.2
        simp only [l, List.mem_append, List.mem_cons]
        constructor
        · rintro (h₁ | h₁ | h₁ | h₁) <;> simp [h₁]
        · rintro (h₁ | h₁ | h₁ | h₁ | h₁)
          · exact Or.inl h₁
          · exact Or.inr (Or.inl h₁)
          · exact absurd h₁ hw
          · exact Or.inr (Or.inr (Or.inl h₁))
          · exact Or.inr (Or.inr (Or.inr h₁))
      · rw [← hmem, h]
        rcases hcdyz with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp
    · have hw : ∀ w ∈ (p v).support, w ∈ ({x}ᶜ : Set V) := fun w hw' hwx =>
        hxv ((Set.mem_singleton_iff.1 hwx) ▸ hw')
      refine ⟨⟨_, _, ((p v).induce _ hw).mapLe le_sup_left, ?_, fun w => ?_⟩, fun h => ?_⟩
      · rw [Walk.isPath_mapLe, Walk.isPath_def, Walk.support_induce, List.nodup_attachWith]
        exact (hpath v).support_nodup
      · rw [Walk.support_mapLe_eq_support, Walk.support_induce, List.mem_attachWith]
        exact hmem v w
      · exact absurd ((hmem v x).2 h) hxv
  choose hq hy using hnew
  refine ⟨T', hT', fun v => Subtype.val ⁻¹' S v, hq, fun u v huv => ?_⟩
  rw [hG u v huv]
  constructor
  · rintro ⟨w, hu, hv⟩
    by_cases hwx : w = x
    · subst hwx
      exact ⟨y', hy u hu, hy v hv⟩
    · exact ⟨⟨w, hwx⟩, hu, hv⟩
  · rintro ⟨w, hu, hv⟩
    exact ⟨w.val, hu, hv⟩

/-- In a nontrivial finite tree on `k` vertices, if `2 * E.card < k + 2`, then some vertex
outside `E` has degree one or two. -/
private theorem exists_low_degree [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (E : Finset V) (hE : 2 * E.card < Fintype.card V + 2) :
    ∃ x ∉ E, T.degree x = 1 ∨ T.degree x = 2 := by
  classical
  by_contra! h
  have hpos : ∀ x, 0 < T.degree x := fun x => hT.connected.preconnected.degree_pos_of_nontrivial x
  have h₃ : ∀ x ∈ Eᶜ, 3 ≤ T.degree x := fun x hx => by
    have := hpos x
    have := h x (Finset.mem_compl.1 hx)
    omega
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedges := hT.card_edgeFinset
  rw [← Finset.sum_add_sum_compl E] at hsum
  have hlo₁ : E.card • 1 ≤ ∑ x ∈ E, T.degree x := Finset.card_nsmul_le_sum _ _ _ fun x _ => hpos x
  have hlo₂ : Eᶜ.card • 3 ≤ ∑ x ∈ Eᶜ, T.degree x := Finset.card_nsmul_le_sum _ _ _ h₃
  have hc := Finset.card_compl E
  simp only [smul_eq_mul] at hlo₁ hlo₂
  have := E.card_le_univ
  omega

/-- For `n ≥ 1`, a representation on a finite tree with more than `4 n` vertices can be shrunk
by one vertex. -/
private theorem PathRep.shrink [Fintype V] {G : SimpleGraph (Fin n)} (h : PathRep G V)
    (hV : 4 * n < Fintype.card V) (hn : 0 < n) :
    ∃ x : V, PathRep G ↥({x}ᶜ : Set V) := by
  classical
  obtain ⟨T, hT, S, hp, hG⟩ := h
  choose a b p hpath hmem using hp
  let E : Finset V := Finset.univ.image a ∪ Finset.univ.image b
  have hE : E.card ≤ 2 * n := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := a)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := b)
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨x, hxE, hdeg⟩ := exists_low_degree hT E (by omega)
  have hxa : ∀ v, x ≠ a v := fun v h =>
    hxE (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ v)))
  have hxb : ∀ v, x ≠ b v := fun v h =>
    hxE (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ v)))
  refine ⟨x, ?_⟩
  rcases hdeg with h₁ | h₂
  · refine shrink_leaf hT (fun v => ⟨a v, b v, p v, hpath v, hmem v⟩) hG h₁ fun v hv => ?_
    obtain ⟨-, -, c, d, -, hcx, hxd, hcd, -⟩ :=
      interior (hpath v) ((hmem v x).2 hv) (hxa v) (hxb v)
    have := two_le_degree hcx hxd hcd
    omega
  · have hc2 : (T.neighborFinset x).card = 2 := by rw [card_neighborFinset_eq_degree]; exact h₂
    obtain ⟨y, z, hyz, hnb⟩ := Finset.card_eq_two.1 hc2
    exact shrink_two hT p hpath hmem hG hxa hxb hyz hnb

/-- For `n ≥ 1`, every finite representation can be replaced by one on a tree with at most
`4 n` vertices. -/
private theorem PathRep.small (hn : 0 < n) {G : SimpleGraph (Fin n)} :
    ∀ (k : ℕ) (V : Type) [Fintype V], Fintype.card V = k → PathRep G V →
      ∃ m ≤ 4 * n, PathRep G (Fin m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro V _ hk h
    by_cases hsmall : k ≤ 4 * n
    · exact ⟨k, hsmall, h.of_equiv (Fintype.equivFinOfCardEq hk)⟩
    · classical
      obtain ⟨x, hx⟩ := h.shrink (by omega) hn
      have hcard : Fintype.card ↥({x}ᶜ : Set V) = k - 1 := by
        rw [Fintype.card_compl_set, Set.card_singleton, hk]
      exact ih (k - 1) (by omega) _ hcard hx

/-- An undirected path graph has a representation on some `Fin m`. -/
private theorem pathRep_of_isUndirectedPathGraph {G : SimpleGraph (Fin n)}
    (h : DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph G) :
    ∃ m, PathRep G (Fin m) := by
  obtain ⟨m, T, hT, P, hp, hG⟩ := h
  refine ⟨m, T, hT, fun v => ↑(P v), fun v => ?_, fun u v huv => ?_⟩
  · obtain ⟨a, b, p, hpp, hP⟩ := hp v
    exact ⟨a, b, p, hpp, fun w => by simp only [← hP, Finset.mem_coe, List.mem_toFinset]⟩
  · rw [hG u v huv, ← Finset.coe_inter, Finset.coe_nonempty]

-- **Small hosts.** An undirected path graph on `n ≥ 1` vertices is the intersection graph of
-- paths in a tree with at most `4 n` vertices.
public theorem exists_small_host {G : SimpleGraph (Fin n)} (hn : 0 < n)
    (h : DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph G) :
    ∃ m ≤ 4 * n, ∃ T : SimpleGraph (Fin m), T.IsTree ∧
      ∃ P : Fin n → Finset (Fin m),
        (∀ v, ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧ p.support.toFinset = P v) ∧
          ∀ u v, u ≠ v → (G.Adj u v ↔ (P u ∩ P v).Nonempty) := by
  obtain ⟨m₀, h₀⟩ := pathRep_of_isUndirectedPathGraph h
  obtain ⟨m, hm, T, hT, S, hp, hG⟩ := PathRep.small hn m₀ (Fin m₀) (Fintype.card_fin _) h₀
  choose a b p hpath hmem using hp
  refine ⟨m, hm, T, hT, fun v => (p v).support.toFinset, fun v => ⟨a v, b v, p v, hpath v, rfl⟩,
    fun u v huv => ?_⟩
  rw [hG u v huv]
  constructor
  · rintro ⟨w, hu, hv⟩
    exact ⟨w, Finset.mem_inter.2 ⟨List.mem_toFinset.2 ((hmem u w).2 hu),
      List.mem_toFinset.2 ((hmem v w).2 hv)⟩⟩
  · rintro ⟨w, hw⟩
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hw
    exact ⟨w, (hmem u w).1 hw.1, (hmem v w).1 hw.2⟩

end SmallHosts

/-! ### Trees from parent maps -/

-- A parent map that lowers a depth at every vertex but a root `r` defines a tree.
public theorem isTree_of_parent {m : ℕ} (r : Fin m) (par : Fin m → Fin m) (dep : Fin m → ℕ)
    (h : ∀ a, a ≠ r → dep (par a) < dep a) :
    (SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b).IsTree := by
  classical
  set T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hne : ∀ a, a ≠ r → a ≠ par a := fun a har he => by
    have := h a har
    rw [← he] at this
    exact lt_irrefl _ this
  have hpar : ∀ a, a ≠ r → T.Adj a (par a) := fun a har =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne a har, Or.inl ⟨har, rfl⟩⟩
  have hreach : ∀ d, ∀ a, dep a = d → T.Reachable a r := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a had
      by_cases har : a = r
      · rw [har]
      · exact (hpar a har).reachable.trans (ih _ (had ▸ h a har) _ rfl)
  have : Nonempty (Fin m) := ⟨r⟩
  have hconn : T.Connected := ⟨fun a b => (hreach _ a rfl).trans (hreach _ b rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let f : {a : Fin m // a ≠ r} → T.edgeSet := fun a => ⟨s(a.1, par a.1), hpar a.1 a.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have := congrArg Subtype.val hab
      simp only [f, Sym2.eq_iff] at this
      rcases this with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h₁
      · have h₃ := h a ha
        have h₄ := h b hb
        rw [h₂] at h₃
        rw [← h₁] at h₄
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := he
        rw [SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨⟨u, hu⟩, rfl⟩
        · exact ⟨⟨v, hv⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have := r.pos
  omega

/-! ### The check on decoded instances -/

-- A node record `(w, d, p)`: the host-tree node `w`, its depth `d` and its parent `p`.
public abbrev NRec := ℕ × ℕ × ℕ

-- A path record `(v, L)`: the vertex `v` and the host-tree nodes `L` of its path, in order.
public abbrev PRec := ℕ × List ℕ

/-- A certificate `(R, Q, V)`: the node records `R` of a host tree, the path records `Q` and the
circuit `V`. -/
private abbrev Certificate := List NRec × List PRec × List ℕ

-- The record `ρ` is that of the root `0`, or some record of `R` is that of its parent and has
-- smaller depth.
@[expose] public def recOk (R : List NRec) (ρ : NRec) : Bool :=
  decide (ρ.1 = 0) || R.any fun σ => decide (σ.1 = ρ.2.2) && decide (σ.2.1 < ρ.2.1)

-- Some record of `R`, not that of the root, makes `b` the parent of `a` or `a` that of `b`.
@[expose] public def treeAdj (R : List NRec) (a b : ℕ) : Bool :=
  R.any fun ρ => decide (ρ.1 ≠ 0) && (decide (ρ.1 = a ∧ ρ.2.2 = b) || decide (ρ.1 = b ∧ ρ.2.2 = a))

-- The nodes of the path record `P` are distinct and below `m`, and each is joined in the host
-- tree to the next, the last one to the sentinel `m` (a step that always passes). The length test
-- fails only for an empty list.
@[expose] public def pathOk (m : ℕ) (R : List NRec) (P : PRec) : Bool :=
  decide P.2.Nodup && P.2.all (fun a => decide (a < m)) &&
    (decide (P.2.length = (P.2.tail ++ [m]).length) &&
      (P.2.zip (P.2.tail ++ [m])).all fun q => decide (q.2 = m) || treeAdj R q.1 q.2)

-- The lists `L` and `L'` share an entry.
@[expose] public def meets (L L' : List ℕ) : Bool := L.any fun a => L'.contains a

-- The path records `P` and `Q` are those of one vertex, or their vertices are joined exactly
-- when their paths meet.
@[expose] public def cellOk (es : Edges) (P Q : PRec) : Bool :=
  decide (P.1 = Q.1) || (linked es P.1 Q.1 == meets P.2 Q.2)

/-- The check of a certificate `(R, Q, V)` against an instance `(n, E)`. -/
private def check (n : ℕ) (es : Edges) (R : List NRec) (Ps : List PRec) (vs : List ℕ) : Bool :=
  decide (2 < n) && decide (es.Nodup ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) &&
    ascending (·.1) R (R.length, 0, 0) && R.all (recOk R) &&
    decide (Ps.length = n) && ascending (·.1) Ps (n, []) && Ps.all (pathOk R.length R) &&
    Ps.all (fun P => Ps.all (cellOk es P)) &&
    decide (vs.length = n) && decide vs.Nodup && vs.all (fun a => decide (a < n)) &&
    (vs.zip (vs.tail ++ [vs.headD 0])).all fun q => linked es q.1 q.2

-- Records with strictly increasing keys below `k`, `k` of them, have every key below `k` and are
-- determined by their keys.
public theorem keys_of_ascending {β : Type} {l : List (ℕ × β)} {s : ℕ × β}
    (h : ascending (·.1) l s = true) (hl : l.length = s.1) :
    (∀ j < s.1, ∃ ρ ∈ l, ρ.1 = j) ∧ (∀ ρ ∈ l, ∀ σ ∈ l, ρ.1 = σ.1 → ρ = σ) ∧ l ≠ [] ∧
      ∀ ρ ∈ l, ρ.1 < s.1 := by
  obtain ⟨hne, hp, hb⟩ := ascending_iff.1 h
  refine ⟨fun j hj => ?_, fun ρ hρ σ hσ he => ?_, hne, hb⟩
  · have := mem_of_pairwise hp (fun a ha => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 ha
      exact hb ρ hρ) (by simp [hl]) hj
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 this
    exact ⟨ρ, hρ, rfl⟩
  · exact List.inj_on_of_nodup_map (hp.imp ne_of_lt) hρ hσ he

-- A chain whose last step may go to a sentinel `s` gives a chain of the list.
public theorem isChain_of_zip {R : ℕ → ℕ → Prop} {L : List ℕ} {s : ℕ} (hne : L ≠ [])
    (h : ∀ q ∈ L.zip (L.tail ++ [s]), R q.1 q.2) : L.IsChain R := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : (a :: l ++ [s]).IsChain R := by
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    exact ⟨by simp, fun {x y} hq => h (x, y) hq⟩
  exact this.left_of_append

/-- Let `L` be a nonempty list of distinct numbers below `m`, each related by `R` to the next, and
let `R`-related numbers below `m` be adjacent in the graph `G` on `Fin m`. Then `L` lists the
vertices of a path of `G` from its first entry to its last. -/
private theorem exists_isPath {m : ℕ} {G : SimpleGraph (Fin m)} {R : ℕ → ℕ → Prop} {L : List ℕ}
    (hne : L ≠ []) (hlt : ∀ a ∈ L, a < m) (hnd : L.Nodup) (hL : L.IsChain R)
    (hR : ∀ a b (ha : a < m) (hb : b < m), R a b → G.Adj ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ p : G.Walk ⟨L.head hne, hlt _ (L.head_mem hne)⟩ ⟨L.getLast hne, hlt _ (L.getLast_mem hne)⟩,
      p.IsPath ∧ p.support.map Fin.val = L := by
  refine ⟨(SimpleGraph.Walk.ofSupport (L.pmap Fin.mk hlt) (by simpa using hne)
    (List.isChain_pmap_of_isChain hR hL hlt)).copy (List.head_pmap ..) (List.getLast_pmap ..),
    ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_ofSupport]
    exact hnd.pmap fun _ _ _ _ h => Fin.mk.inj h
  · simp [SimpleGraph.Walk.support_ofSupport, List.map_pmap]

/-- **Soundness.** A passing certificate gives a well-formed instance with a Hamiltonian
circuit. -/
private theorem check_sound {n : ℕ} {es : Edges} {R : List NRec} {Ps : List PRec} {vs : List ℕ}
    (h : check n es R Ps vs = true) :
    WellFormed (n, es) ∧ HamiltonianCycleUndirectedFeasible (n, es) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hwf⟩, hRasc⟩, hRok⟩, hPlen⟩, hPasc⟩, hPok⟩, hcell⟩, hvlen⟩, hvnd⟩, hvlt⟩,
    hcyc⟩ := h
  obtain ⟨hRkey, hRuniq, hRne, hRlt⟩ := keys_of_ascending hRasc rfl
  obtain ⟨hPkey, -, -, -⟩ := keys_of_ascending hPasc hPlen
  set m := R.length
  have hm : 0 < m := List.length_pos_of_ne_nil hRne
  choose! ρ hρR hρkey using hRkey
  have hparent : ∀ j < m, j ≠ 0 → (ρ j).2.2 < m ∧ (ρ (ρ j).2.2).2.1 < (ρ j).2.1 := by
    intro j hj hj0
    have hok := hRok (ρ j) (hρR j hj)
    simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hok
    rcases hok with h0 | ⟨σ, hσ, hσ₁, hσ₂⟩
    · exact absurd ((hρkey j hj).symm.trans h0) hj0
    · have hlt : (ρ j).2.2 < m := hσ₁ ▸ hRlt σ hσ
      refine ⟨hlt, ?_⟩
      rw [hRuniq _ (hρR _ hlt) _ hσ (by rw [hρkey _ hlt, hσ₁])]
      exact hσ₂
  let r : Fin m := ⟨0, hm⟩
  let par : Fin m → Fin m := fun a => if h : (ρ a).2.2 < m then ⟨(ρ a).2.2, h⟩ else a
  let dep : Fin m → ℕ := fun a => (ρ a).2.1
  have hne0 : ∀ a : Fin m, a ≠ r → (a : ℕ) ≠ 0 := fun a har h => har (Fin.ext h)
  have hpar : ∀ a : Fin m, a ≠ r → ((par a : Fin m) : ℕ) = (ρ a).2.2 := fun a har => by
    simp [par, (hparent a a.2 (hne0 a har)).1]
  have hdep : ∀ a, a ≠ r → dep (par a) < dep a := by
    intro a har
    have := (hparent a a.2 (hne0 a har)).2
    simp only [dep]
    rwa [hpar a har]
  let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hT : T.IsTree := isTree_of_parent r par dep hdep
  have hadj₁ : ∀ (a b : Fin m) (σ : NRec), σ ∈ R → σ.1 ≠ 0 → σ.1 = a → σ.2.2 = b → T.Adj a b := by
    intro a b σ hσ hσ0 hσa hσb
    have har : a ≠ r := fun h => hσ0 (by rw [hσa, h])
    have hσeq : ρ a = σ := hRuniq _ (hρR a a.2) _ hσ (by rw [hρkey a a.2, hσa])
    have hpa : par a = b := Fin.ext (by rw [hpar a har, hσeq, hσb])
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => ?_, Or.inl ⟨har, hpa⟩⟩
    have := hdep a har
    rw [hpa, ← hab] at this
    exact lt_irrefl _ this
  have hadj : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), b = m ∨ treeAdj R a b = true →
      T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb h
    simp only [hb.ne, false_or, treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨σ, hσ, hσ0, (⟨hσa, hσb⟩ | ⟨hσb, hσa⟩)⟩ := h
    · exact hadj₁ ⟨a, ha⟩ ⟨b, hb⟩ σ hσ hσ0 hσa hσb
    · exact (hadj₁ ⟨b, hb⟩ ⟨a, ha⟩ σ hσ hσ0 hσb hσa).symm
  choose! Q hQP hQkey using hPkey
  simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hPok
  refine ⟨⟨⟨by omega, hwf⟩, m, T, hT, fun v => {w | w.val ∈ (Q v).2}, fun v => ?_,
    fun u v huv => ?_⟩, hn, ?_⟩
  · obtain ⟨⟨hnd, hlt⟩, hlen, hch⟩ := hPok (Q v) (hQP v v.2)
    have hne : (Q v).2 ≠ [] := fun h => by simp [h] at hlen
    obtain ⟨p, hp, hs⟩ := exists_isPath hne hlt hnd (isChain_of_zip hne hch) hadj
    exact ⟨_, _, p, hp, by ext w; simp [← hs, Fin.val_inj]⟩
  · have hc := hcell (Q u) (hQP u u.2) (Q v) (hQP v v.2)
    simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hQkey u u.2,
      hQkey v v.2] at hc
    rw [← linked_iff, hc.resolve_left (fun h => huv (Fin.ext h))]
    simp only [meets, List.any_eq_true, List.contains_iff_mem, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_filter_univ]
    exact ⟨fun ⟨a, hu, hv⟩ => ⟨⟨a, (hPok _ (hQP u u.2)).1.2 a hu⟩, hu, hv⟩,
      fun ⟨w, hw⟩ => ⟨w.val, hw⟩⟩
  · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (l := vs) (by rintro rfl; simp at hvlen; omega)
    have hcl : (a :: l ++ [a]).IsChain fun x y => linked es x y = true := by
      rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      exact ⟨by simp, fun {x y} hq => hcyc (x, y) (by simpa using hq)⟩
    obtain ⟨p, hp, hs⟩ := exists_isPath (G := Graph (n, es)) (List.cons_ne_nil a l) hvlt hvnd
      hcl.left_of_append fun x y hx hy => (linked_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).1
    have hlen : p.length + 1 = n := by
      rw [← p.length_support, ← List.length_map Fin.val, hs, hvlen]
    refine (SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.2
      ⟨hp, by rw [Fintype.card_fin]; omega⟩).isHamiltonian_of_adj ?_ (by omega)
    exact (linked_iff.1 (hcl.rel_getLast_head_of_append (List.cons_ne_nil a l)
      (List.cons_ne_nil a []))).symm

-- A chain of a list followed by a sentinel `s` gives the test on consecutive pairs.
public theorem zip_of_isChain {R : ℕ → ℕ → Prop} {L : List ℕ} {s : ℕ} (hne : L ≠ [])
    (h : (L ++ [s]).IsChain R) : ∀ q ∈ L.zip (L.tail ++ [s]), R q.1 q.2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.cons_append, ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂,
    List.forall₂_iff_zip] at h
  intro q hq
  exact h.2 hq

-- A bound on the encoding of a node record with entries below `M`.
public theorem length_encode_nrec_le (ρ : NRec) {M : ℕ} (h₁ : ρ.1 < M) (h₂ : ρ.2.1 < M)
    (h₃ : ρ.2.2 < M) : (bitEncode ρ).length ≤ 5 * M + 2 := by
  have hs : ∀ a : ℕ, a < M → a.size ≤ M := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  change (delimit (bitEncode ρ.1) ++ (delimit (bitEncode ρ.2.1) ++ bitEncode ρ.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs _ h₁
  have := hs _ h₂
  have := hs _ h₃
  omega

/-- A list of records with the keys `0, …, k - 1` in order, where `k > 0` is the key of `s`, ascends
towards `s`. -/
private theorem ascending_range {β : Type} {l : List (ℕ × β)} {s : ℕ × β} (hs : 0 < s.1)
    (h : l.map (·.1) = List.range s.1) : ascending (·.1) l s = true :=
  ascending_iff.2 ⟨by rintro rfl; simp at h; omega, h ▸ List.pairwise_lt_range,
    fun _ ha => List.mem_range.1 (h ▸ List.mem_map_of_mem ha)⟩

/-- **Completeness.** For every `M` that is at least eight times the number of edges, a well-formed
feasible instance passes a certificate whose length is at most the stated cubic polynomial in
`M`. -/
private theorem check_complete {n M : ℕ} {es : Edges} (hw : WellFormed (n, es))
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) (hM : 8 * es.length ≤ M) :
    ∃ c : Certificate, check n es c.1 c.2.1 c.2.2 = true ∧ (bitEncode c).length ≤
      2 * (M * (2 * (5 * M + 2) + 1)) + 1 +
        (2 * (M * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1)) + 1 + M * (2 * M + 1)) := by
  classical
  obtain ⟨hn3, hg⟩ := hf
  change 3 ≤ n at hn3
  obtain ⟨⟨hn0, hgc⟩, hupg⟩ := hw
  obtain ⟨m, hm4, T₀, hT₀, P, hp, hG⟩ := exists_small_host (by omega) hupg
  choose a b p hpath hsupp using hp
  have : Nonempty (Fin m) := hT₀.connected.nonempty
  have hm : 0 < m := Fin.pos_iff_nonempty.2 this
  let r : Fin m := ⟨0, hm⟩
  have hex : ∀ w : Fin m, w ≠ r → ∃ q, T₀.Adj w q ∧ T₀.dist r q + 1 = T₀.dist r w :=
    fun w hw => SimpleGraph.exists_parent hT₀.connected hw
  choose! par hpar using hex
  have hdep : ∀ w, w ≠ r → T₀.dist r (par w) < T₀.dist r w := fun w hw => by
    have := (hpar w hw).2
    omega
  let Trec := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hTrec : Trec.IsTree := isTree_of_parent r par (T₀.dist r) hdep
  have hle : Trec ≤ T₀ := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hpar u hu).1
    · exact (hpar v hv).1.symm
  have hge : T₀ ≤ Trec := (SimpleGraph.isTree_iff_minimal_connected.1 hT₀).2 hTrec.connected hle
  -- The certificate.
  let R : List NRec := (List.finRange m).map fun w : Fin m => (w.val, T₀.dist r w, (par w).val)
  let L : Fin n → List ℕ := fun v => (p v).support.map Fin.val
  let Ps : List PRec := (List.finRange n).map fun v : Fin n => (v.val, L v)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, w₀, q, hadj₀, hq, -⟩ :=
    SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.1 hg
  let vs : List ℕ := q.support.map Fin.val
  have hvslen : vs.length = n := by simp [vs, hq.length_support]
  have hvslt : ∀ a ∈ vs, a < n := by simp [vs]
  have hRlen : R.length = m := by simp [R]
  refine ⟨(R, Ps, vs), ?_, ?_⟩
  · have hmemR : ∀ w : Fin m, (w.val, T₀.dist r w, (par w).val) ∈ R := fun w =>
      List.mem_map.2 ⟨w, List.mem_finRange w, rfl⟩
    have htree : ∀ u v : Fin m, T₀.Adj u v → treeAdj R u v = true := by
      intro u v huv
      have h := hge huv
      rw [SimpleGraph.fromRel_adj] at h
      simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      rcases h.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨_, hmemR u, fun h => hu (Fin.ext h), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hmemR v, fun h => hv (Fin.ext h), Or.inr ⟨rfl, rfl⟩⟩
    simp only [check, hRlen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hgc⟩, ascending_range hm ?_⟩, ?_⟩, by simp [Ps]⟩,
      ascending_range hn0 ?_⟩, ?_⟩, ?_⟩, hvslen⟩,
      hq.isPath.support_nodup.map Fin.val_injective⟩, hvslt⟩, ?_⟩
    · simp [R, Function.comp_def]
    · intro ρ hρ
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
      by_cases hw : w = r
      · exact Or.inl (by rw [hw])
      · exact Or.inr ⟨_, hmemR (par w), rfl, hdep w hw⟩
    · simp [Ps, Function.comp_def]
    · intro P hP
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP
      have hLne : L v ≠ [] := by simp [L]
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨(hpath v).support_nodup.map Fin.val_injective, by simp [L]⟩, ?_, ?_⟩
      · have := List.length_pos_of_ne_nil hLne
        simp only [List.length_append, List.length_tail, List.length_singleton]
        omega
      · refine zip_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true) hLne ?_
        refine List.isChain_append.2 ⟨?_, .singleton _, fun _ _ _ hy => Or.inl ?_⟩
        · rw [List.isChain_map]
          exact (p v).isChain_adj_support.imp fun u w huw => Or.inr (htree u w huw)
        · simpa using hy.symm
    · intro P hP Q hQ
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hP
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hQ
      simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      by_cases huv : u = v
      · exact Or.inl (by rw [huv])
      refine Or.inr (Bool.eq_iff_iff.2 ?_)
      rw [linked_iff, hG u v huv]
      simp [meets, L, Finset.Nonempty, ← hsupp, Fin.val_inj]
    · have hclosed : vs ++ [vs.headD 0] = (q.concat hadj₀.symm).support.map Fin.val := by
        simp [vs, List.headD_eq_head?_getD, List.head?_eq_some_head,
          SimpleGraph.Walk.support_concat]
      refine zip_of_isChain (R := fun a b => linked es a b = true) (by simp [vs]) ?_
      rw [hclosed, List.isChain_map]
      exact (q.concat hadj₀.symm).isChain_adj_support.imp fun _ _ => linked_iff.2
  · -- The size of the certificate.
    have hn2 : n ≤ 2 * es.length := vertices_le hn3 hg
    have hnM : n ≤ M := by omega
    have hmM : m ≤ M := (show m ≤ 4 * n from hm4).trans (by omega)
    have hdist : ∀ w : Fin m, T₀.dist r w < M := fun w => by
      obtain ⟨q', hq', hlen⟩ := hT₀.connected.exists_path_of_dist r w
      have := hq'.length_lt
      rw [Fintype.card_fin, hlen] at this
      exact this.trans_le hmM
    rw [length_encode_prod, length_encode_prod]
    have h₁ : (bitEncode R).length ≤ M * (2 * (5 * M + 2) + 1) := by
      refine (length_encode_list_le R _ fun ρ hρ => ?_).trans
        (Nat.mul_le_mul_right _ (hRlen.trans_le hmM))
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      exact length_encode_nrec_le _ (w.2.trans_le hmM) (hdist w) ((par w).2.trans_le hmM)
    have h₂ : (bitEncode Ps).length ≤ M * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1) := by
      refine (length_encode_list_le Ps _ fun P hP => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa [Ps] using hnM))
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP
      have hL := bounded_nat_list_encode_length_le (L v) M
        (by simpa [L] using (hpath v).support_nodup.length_le_card.trans (by simpa using hmM))
        (by simpa [L] using fun (w : Fin m) _ => w.2.trans_le hmM)
      have := Nat.size_le.2 ((v.2.trans_le hnM).trans Nat.lt_two_pow_self)
      simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have h₃ := bounded_nat_list_encode_length_le vs M (hvslen.trans_le hnM)
      fun a ha => (hvslt a ha).trans_le hnM
    dsimp only
    omega

/-! ### The check is polynomial-time -/

/-- `linked es a b` tests that `a ≠ b` and that `(a, b)` or `(b, a)` is in the edge list `es`. -/
private theorem linked_eq (es : Edges) (a b : ℕ) : linked es a b =
    (!decide (a = b) && (decide ((a, b) ∈ es) || decide ((b, a) ∈ es))) := by
  have h := linked_iff (n := max a b + 1) (es := es) (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩)
  change _ ↔ _ ≠ _ ∧ ((a, b) ∈ es ∨ (b, a) ∈ es) at h
  rw [Bool.eq_iff_iff, h]
  simp

attribute [local fun_prop] PolyRaw.tail PolyRaw.zip in
/-- The check is a raw polynomial-time map of the instance and the certificate. -/
private theorem polyRaw_check : PolyRaw fun z : HamiltonianCycleUndirectedInstance × Certificate =>
    check z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold check ascending recOk pathOk treeAdj cellOk meets
  simp only [linked_eq, ← List.dedup_eq_self, List.contains_eq_mem, _root_.beq_eq_decide,
    Bool.decide_and, List.decide_forall_mem, decide_not, ne_eq]
  fun_prop

/-! ### The tests on raw bit strings -/

open MaximumLeafSpanningTree (decode_shift keyLtRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)

/-- The record `σ` is that of the parent of the record `ρ` and has smaller depth, read on
`delimit ρ ++ σ`. -/
private def parentRaw (ρ σ : Bits) : Bool :=
  decide (decodeNat (firstFrame σ) = decodeNat (afterFrame (afterFrame ρ))) &&
    decide (decodeNat (firstFrame (afterFrame σ)) < decodeNat (firstFrame (afterFrame ρ)))

-- `recOk` on raw records, read on `delimit R ++ ρ`.
public def recOkRaw (R ρ : Bits) : Bool :=
  (firstFrame ρ).isEmpty || anyF parentRaw ρ R

/-- The record `ρ`, not that of the root, makes one of the raw numbers `a` and `b` the parent of
the other, read on `delimit (delimit a ++ b) ++ ρ`. -/
private def edgeRaw (ab ρ : Bits) : Bool :=
  !(firstFrame ρ).isEmpty &&
    (decide (decodeNat (firstFrame ρ) = decodeNat (firstFrame ab)) &&
        decide (decodeNat (afterFrame (afterFrame ρ)) = decodeNat (afterFrame ab)) ||
      decide (decodeNat (firstFrame ρ) = decodeNat (afterFrame ab)) &&
        decide (decodeNat (afterFrame (afterFrame ρ)) = decodeNat (firstFrame ab)))

/-- `treeAdj` on raw records and numbers. -/
private def treeAdjRaw (R a b : Bits) : Bool := anyF edgeRaw (delimit a ++ b) R

/-- One step of a raw path: to the sentinel `m` or along the host tree, read on
`delimit (delimit (delimit M ++ R) ++ a) ++ b`. -/
private def chainRaw (c a b : Bits) : Bool :=
  decide (decodeNat b = decodeNat (firstFrame c)) || treeAdjRaw (afterFrame c) a b

/-- The raw number `a` is below the raw number `M`, read on `delimit M ++ a`. -/
private def belowRaw (M a : Bits) : Bool := decide (decodeNat a < decodeNat M)

-- `pathOk` on a raw path record, read on `delimit (delimit M ++ R) ++ P`.
public def pathOkRaw (c P : Bits) : Bool :=
  nodupRaw true (afterFrame P) && allF belowRaw (firstFrame c) (afterFrame P) &&
    all2 chainRaw c (afterFrame P) (afterFrame (afterFrame P) ++ delimit (firstFrame c))

-- `meets` on raw lists.
@[expose] public def meetsRaw (L L' : Bits) : Bool := anyF natMemRaw L' L

/-- `cellOk` on raw path records, read on `delimit (delimit E ++ P) ++ Q`. -/
private def cellRaw (c Q : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame Q)) ||
    (adjacent (firstFrame c) (firstFrame (afterFrame c)) (firstFrame Q) ==
      meetsRaw (afterFrame (afterFrame c)) (afterFrame Q))

-- `cellOk` against every raw path record, read on `delimit (delimit E ++ Ps) ++ P`.
public def rowRaw (c P : Bits) : Bool := allF cellRaw (delimit (firstFrame c) ++ P) (afterFrame c)

/-! ### The raw tests read the decoded values -/

private theorem isEmpty_eq {p : Bits} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    p.isEmpty = decide (a = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← decodeNat_eq_zero_iff,
    Option.some.inj h]

-- The raw test of increasing keys, with a raw sentinel, computes `ascending`.
public theorem ascRaw_eq {β : Type} [BitstringEncoding β] {X S : Bits} {l : List (ℕ × β)}
    {s : ℕ × β} (hX : bitDecode X = some l) (hS : bitDecode S = some s) :
    all2 keyLtRaw [] X (afterFrame X ++ delimit S) = ascending (·.1) l s := by
  rw [all2_decode hX (decode_shift hX hS) (Q := fun a b => decide (a.1 < b.1))]
  · rfl
  · intro x y a b hx hy
    simp only [keyLtRaw, Option.some.inj (decode_pair_fields hx).1,
      Option.some.inj (decode_pair_fields hy).1]

public theorem recOkRaw_eq {Rw ρw : Bits} {R : List NRec} {ρ : NRec}
    (hR : bitDecode Rw = some R) (hρ : bitDecode ρw = some ρ) :
    recOkRaw Rw ρw = recOk R ρ := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hρ
  obtain ⟨h₂₁, h₂₂⟩ := decode_pair_fields h₂
  rw [recOkRaw, recOk, isEmpty_eq h₁,
    anyF_decode hR (Q := fun σ => decide (σ.1 = ρ.2.2) && decide (σ.2.1 < ρ.2.1))]
  intro σw σ hσ
  obtain ⟨g₁, g₂⟩ := decode_pair_fields hσ
  obtain ⟨g₂₁, -⟩ := decode_pair_fields g₂
  simp only [parentRaw, Option.some.inj g₁, Option.some.inj g₂₁, Option.some.inj h₂₁,
    Option.some.inj h₂₂]

private theorem treeAdjRaw_eq {Rw : Bits} {R : List NRec} (hR : bitDecode Rw = some R)
    (a b : Bits) : treeAdjRaw Rw a b = treeAdj R (decodeNat a) (decodeNat b) := by
  rw [treeAdjRaw, treeAdj, anyF_decode hR]
  intro ρw ρ hρ
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hρ
  obtain ⟨-, h₂₂⟩ := decode_pair_fields h₂
  simp only [edgeRaw, isEmpty_eq h₁, Option.some.inj h₁, Option.some.inj h₂₂, firstFrame_delimit,
    afterFrame_delimit, Bool.decide_and, ne_eq, decide_not]

public theorem pathOkRaw_eq {Mw Rw Pw : Bits} {m : ℕ} {R : List NRec} {P : PRec}
    (hM : bitDecode (α := ℕ) Mw = some m) (hR : bitDecode Rw = some R)
    (hP : bitDecode Pw = some P) : pathOkRaw (delimit Mw ++ Rw) Pw = pathOk m R P := by
  obtain ⟨-, hL⟩ := decode_pair_fields hP
  rw [pathOkRaw, pathOk, firstFrame_delimit, nodupRaw_nat hL,
    allF_decode hL (Q := fun a => decide (a < m)) (fun x a hx => by
      simp only [belowRaw, Option.some.inj hx, Option.some.inj hM]),
    all2_decode hL (decode_shift hL hM) (Q := fun a b => decide (b = m) || treeAdj R a b)]
  intro x y a b hx hy
  simp only [chainRaw, firstFrame_delimit, afterFrame_delimit, treeAdjRaw_eq hR,
    Option.some.inj hx, Option.some.inj hy, Option.some.inj hM]

public theorem meetsRaw_eq {Lw Lw' : Bits} {L L' : List ℕ} (hL : bitDecode Lw = some L)
    (hL' : bitDecode Lw' = some L') : meetsRaw Lw Lw' = meets L L' := by
  rw [meetsRaw, meets, anyF_decode hL]
  intro x a hx
  rw [natMemRaw_eq hL', Option.some.inj hx]

public theorem rowRaw_eq {Ew Pw Qw : Bits} {es : Edges} {Ps : List PRec} {P : PRec}
    (hE : bitDecode Ew = some es) (hPs : bitDecode Pw = some Ps) (hP : bitDecode Qw = some P) :
    rowRaw (delimit Ew ++ Pw) Qw = Ps.all (cellOk es P) := by
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit, allF_decode hPs]
  intro x Q hx
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hP
  obtain ⟨g₁, g₂⟩ := decode_pair_fields hx
  simp only [cellRaw, firstFrame_delimit, afterFrame_delimit,
    adjacent_eq hE (Option.some.inj h₁) (Option.some.inj g₁), meetsRaw_eq h₂ g₂,
    Option.some.inj h₁, Option.some.inj g₁, cellOk]

public theorem decode_nrecSentinel (M : Bits) :
    bitDecode (α := NRec) (delimit M ++ [false]) = some (decodeNat M, 0, 0) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

public theorem decode_precSentinel (N : Bits) :
    bitDecode (α := PRec) (delimit N) = some (decodeNat N, []) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    show delimit N = delimit N ++ [] by simp, undelimit_delimit]
  rfl

/-! ### The raw tests are polynomial-time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

public theorem polyRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hParent : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hA).comp hA))
      (polyNatLt ((hA.comp hA).comp hF) ((hF.comp hA).comp hF))
  exact combine Bool.or ((hA.comp hF).comp polyIsEmpty) (polyAnyF hParent hA hF)

private theorem polyTreeAdj {R a b : Bits → Bits} (hR : IsPolyTime R) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => treeAdjRaw (R s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB ((hA.comp hF).comp polyIsEmpty))
      (combine Bool.or
        (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
          (polyNatEq ((hA.comp hA).comp hA) (hF.comp hA)))
        (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
          (polyNatEq ((hA.comp hA).comp hA) (hF.comp hF))))
  exact polyAnyF hEdge (polyPack ha hb) hR

public theorem polyPathOk : IsPolyTime fun s => pathOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (hA.comp hA) (hF.comp hF))
      (polyTreeAdj (hF.comp hA) (hA.comp hF) (hA.comp hA))
  have hBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  exact combine Bool.and (combine Bool.and (polyNodupRaw true (hA.comp hA))
      (polyAllF hBelow (hF.comp hF) (hA.comp hA)))
    (polyAll2 hChain hF (hA.comp hA)
      (polyAppend ((hA.comp hA).comp hA) ((hF.comp hF).comp polyDelimit)))

public theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMem : IsPolyTime fun s => natMemRaw (firstFrame s) (afterFrame s) := polyNatMemRaw hF hA
  have hCell : IsPolyTime fun s => cellRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF))
      (combine (· == ·) (polyAdjacent (hF.comp hF) ((hF.comp hA).comp hF) (hA.comp hF))
        (polyAnyF hMem (hA.comp hA) ((hF.comp hA).comp hA)))
  exact polyAllF hCell (polyPack (hF.comp hF) hA) (hF.comp hA)

/-! ### Membership in NP -/

/-- **HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem undirectedPathGraphHamiltonianCircuit_mem_NP :
    undirectedPathGraphHamiltonianCircuitDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  let M : Polynomial ℕ := 8 * Polynomial.X
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod hn (polyCanonical_list (polyCanonical_prod hn hn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn)))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn (polyCanonical_list hn)))
        (polyCanonical_list hn)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))
        (polyDecodable_list dn)))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (2 * (M * (2 * (5 * M + 2) + 1)) + 1 +
      (2 * (M * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1)) + 1 + M * (2 * M + 1))) fun i h => ?_
  · cases h : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [undirectedPathGraphHamiltonianCircuitDec, h]
  · have hl := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    simpa [M] using check_complete h.1 h.2 (Nat.mul_le_mul_left 8 hl)

end MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit
