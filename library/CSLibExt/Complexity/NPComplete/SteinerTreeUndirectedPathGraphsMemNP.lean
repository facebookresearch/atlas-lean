/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS (the
parent problem);
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021
(arXiv:2104.14395), Section 4, Corollary 5 ("STEINER TREE is NP-complete when restricted to
undirected path graphs of diameter at most 3"), and Table 1 (STEINER TREE on UNDIRECTED PATH
graphs: N Thm. 4).
-/
module

public import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs is NP-complete

INSTANCE: an undirected path graph `G = (V, E)`, that is, the vertex intersection graph of a
family of paths in an undirected tree, a set `R ⊆ V` of terminals and a positive integer `K`.
QUESTION: is there a subtree of `G` containing every vertex of `R` and having at most `K` edges?

This is STEINER TREE IN GRAPHS ([ND12], `SteinerTreeWanted`) with unit edge weights, restricted
to undirected path graphs. De Figueiredo, de Melo, Sasaki and Silva prove the unweighted problem
NP-complete for undirected path graphs (Corollary 5, from CONNECTED DOMINATING SET on undirected
path graphs, their Theorem 4, by the transformation of White, Farber and Pulleyblank, which keeps
the graph). Their question bounds the number of Steiner vertices `|S|` by `k`; a tree spanning
`S ∪ R` has `|S| + |R| - 1` edges, so their instance `(G, R, k)` is equivalent to ours with
`K = k + |R| - 1`. The instance (vertex count, weighted edge list, terminals, budget), the parent's
well-formedness and the question (a sub-list of the edges of total weight at most `K` connecting
all terminals; a minimal such edge set is a tree) are the parent's, as in
`SteinerTreeSplitGraphsWanted`; the restriction adds to `WellFormed` that every edge has weight
`1`, that the graph `SteinerTree.Graph i i.2.1` is an undirected path graph, that it has at least
one vertex (`0 < n`: the empty graph has no subtree, as in `SteinerTreeChordalBipartiteWanted`), and
`0 < K` (the source's "positive integer").

"Undirected path graph" is the repository's predicate
`DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph` (also used by
`UndirectedPathGraphHamiltonianCircuitWanted`): for some finite tree `T` (Mathlib's
`SimpleGraph.IsTree`) each vertex `v` has the vertex set `P v` of a path in `T` (a
`SimpleGraph.Walk` with `IsPath`), and distinct vertices are adjacent exactly when their paths
share a vertex of `T`.

Membership in NP holds for STEINER TREE IN GRAPHS, and undirected path graphs are recognized in
polynomial time (Gavril, "A recognition algorithm for the intersection graphs of paths in
trees", Discrete Mathematics 23 (1978), 211-227, doi:10.1016/0012-365X(78)90070-5). Vertices
outside the edge list are isolated; they do not affect membership in the class (an isolated
vertex takes a path consisting of a new leaf of `T`), and an isolated terminal makes the instance
a no-instance unless it is the only terminal, so the check runs on the non-isolated vertices and
the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Both halves of NP-completeness described in `WantedExt/README.md` are proved. Membership in
`Cslib.Complexity.NP` is `steinerTreeUndirectedPathGraphs_mem_NP`, proved in this module.
The polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`) is `satDec_polyManyOneRed_steinerTreeUndirectedPathGraphs`, proved in
`CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness`.
`Cslib.Complexity.NPHard.of_polyManyOneRed`, applied to
`Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into NP-hardness, and
`Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-!
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP

A certificate is a pair of a STEINER TREE certificate, accepted by the verifier of
`SteinerTree.steinerTree_mem_NP` within its length bound, and a host-tree model `(m, R, Q)`. The
check `check` of the model asks that

* `0 < n`, `0 < K`, and every edge has weight `1`;
* there are `m` node records `(w, d, p)` of a host tree, with strictly increasing nodes `w` below
  `m`, so each node `0, …, m - 1` has one; the record `(w, d, p)` of each node `w ≠ 0` names a
  parent `p` whose own record has a depth below `d`;
* each path record `(v, L)` lists distinct nodes below `m`, each joined in the tree to the next,
  so they are the nodes of a path; two path records of distinct vertices share a node exactly when
  some edge joins their vertices; and both ends of every edge have a path record.

Vertices without a path record lie on no edge. In the representation built from a passing model
(`check_sound`), each of them gets its own new leaf, joined to the root, so the host tree has
`m + n` nodes. The check requires path records for all edge ends but allows others. For the size
bound, `check_complete` constructs records just for vertex `0` and the edge ends. Conversely
(`check_complete`), the vertex `0` and the edge ends induce an undirected path graph on
`k ≤ 2 |E| + 1` vertices, which by `exists_small_host` has a host tree with at most `4 k` nodes.

The host-tree records and their checks (`recOk`, `treeAdj`, `pathOk`, `meets`), their raw forms
and `exists_small_host` are those of
`CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP`.

* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `verify_of_decode` relates it to
  `check`.
* `steinerTreeUndirectedPathGraphs_mem_NP`: STEINER TREE IN GRAPHS (unit weights) for undirected
  path graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open UndirectedPathGraphHamiltonianCircuit (NRec PRec recOk treeAdj pathOk meets meetsRaw recOkRaw
  pathOkRaw exists_small_host isTree_of_parent keys_of_ascending isChain_of_zip zip_of_isChain
  length_encode_nrec_le ascRaw_eq recOkRaw_eq pathOkRaw_eq meetsRaw_eq decode_nrecSentinel
  polyRecOk polyPathOk)

/-- The edge list of an instance. -/
private abbrev Edges := List (ℕ × ℕ × ℕ)

/-- A host-tree model `(m, R, Q)`: the number `m` of host-tree nodes, the node records `R` and the
path records `Q`. -/
private abbrev Certificate := ℕ × List NRec × List PRec

/-- Some edge of `es` joins `u` and `v`. -/
private def linked (es : Edges) (u v : ℕ) : Bool :=
  es.any fun e => decide (e.1 = u ∧ e.2.1 = v) || decide (e.1 = v ∧ e.2.1 = u)

/-- The path records `P` and `Q` are those of one vertex, or their vertices are joined exactly
when their paths meet. -/
private def cellOk (es : Edges) (P Q : PRec) : Bool :=
  decide (P.1 = Q.1) || (linked es P.1 Q.1 == meets P.2 Q.2)

/-- Some path record belongs to the vertex `a`. -/
private def covered (Ps : List PRec) (a : ℕ) : Bool := Ps.any fun P => decide (P.1 = a)

/-- The check of a host-tree model against an instance `(n, E, R, K)`. -/
private def check (i : SteinerTreeInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2.2) && i.2.1.all (fun e => decide (e.2.2 = 1)) &&
    decide (c.2.1.length = c.1) && ascending (·.1) c.2.1 (c.1, 0, 0) &&
    c.2.1.all (recOk c.2.1) && c.2.2.all (pathOk c.1 c.2.1) &&
    c.2.2.all (fun P => c.2.2.all (cellOk i.2.1 P)) &&
    i.2.1.all (fun e => covered c.2.2 e.1 && covered c.2.2 e.2.1)

private theorem graph_adj {i : SteinerTreeInstance} {es : Edges} {u v : Fin i.1} :
    (SteinerTree.Graph i es).Adj u v ↔ u ≠ v ∧ linked es u v = true := by
  simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_map, Prod.mk.injEq, linked, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  grind

/-- **Soundness.** A passing model gives unit weights, positive `n` and `K`, and an undirected
path graph. -/
private theorem check_sound {i : SteinerTreeInstance} {c : Certificate}
    (h : check i c = true) :
    (∀ e ∈ i.2.1, e.2.2 = 1) ∧
      DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (SteinerTree.Graph i i.2.1) ∧
      0 < i.1 ∧ 0 < i.2.2.2 := by
  classical
  obtain ⟨m, R, Ps⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hK⟩, hunit⟩, hRlen⟩, hRasc⟩, hRok⟩, hPok⟩, hcell⟩, hcov⟩ := h
  refine ⟨hunit, ?_, hn, hK⟩
  set n := i.1
  obtain ⟨hRkey, hRuniq, hRne, hRlt⟩ := keys_of_ascending hRasc hRlen
  have hm : 0 < m := by
    rw [← hRlen]
    exact List.length_pos_of_ne_nil hRne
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
  -- The host tree: the records' tree on the nodes below `m`, and a new leaf `m + v`, joined to
  -- the root `0`, for every vertex `v`.
  let r : Fin (m + n) := ⟨0, by omega⟩
  let par : Fin (m + n) → Fin (m + n) := fun a =>
    if h : a.val < m ∧ (ρ a.val).2.2 < m then ⟨(ρ a.val).2.2, by omega⟩ else r
  let dep : Fin (m + n) → ℕ := fun a => if a.val < m then (ρ a.val).2.1 else (ρ 0).2.1 + 1
  have hdep : ∀ a, a ≠ r → dep (par a) < dep a := by
    intro a har
    have ha0 : a.val ≠ 0 := fun h => har (Fin.ext h)
    by_cases ham : a.val < m
    · obtain ⟨hlt, hd⟩ := hparent a.val ham ha0
      simp [par, dep, ham, hlt, hd]
    · have hp : par a = r := by simp [par, ham]
      rw [hp]
      simp [dep, r, ham, hm]
  let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hT : T.IsTree := isTree_of_parent r par dep hdep
  have hadj₁ : ∀ (a b : ℕ) (σ : NRec), σ ∈ R → σ.1 ≠ 0 → σ.1 = a → σ.2.2 = b →
      ∀ (ha : a < m + n) (hb : b < m + n), T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b σ hσ hσ0 hσa hσb ha hb
    have ham : a < m := hσa ▸ hRlt σ hσ
    have hσeq : ρ a = σ := hRuniq _ (hρR a ham) _ hσ (by rw [hρkey a ham, hσa])
    have hbm : b < m := by
      have := (hparent a ham (fun h => hσ0 (hσa.trans h))).1
      rwa [hσeq, hσb] at this
    have har : (⟨a, ha⟩ : Fin (m + n)) ≠ r := fun h => hσ0 (by
      rw [hσa]
      exact congrArg Fin.val h)
    have hpa : par ⟨a, ha⟩ = ⟨b, hb⟩ := by simp [par, ham, hσeq, hσb, hbm]
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => ?_, Or.inl ⟨har, hpa⟩⟩
    have := hdep _ har
    rw [hpa, ← hab] at this
    exact lt_irrefl _ this
  have hadj : ∀ (a b : ℕ) (ha : a < m + n) (hb : b < m + n), treeAdj R a b = true →
      T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb h
    simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨σ, hσ, hσ0, (⟨hσa, hσb⟩ | ⟨hσb, hσa⟩)⟩ := h
    · exact hadj₁ a b σ hσ hσ0 hσa hσb ha hb
    · exact (hadj₁ b a σ hσ hσ0 hσb hσa hb ha).symm
  -- The nodes of the path of each vertex.
  let nodes : ℕ → List ℕ := fun v =>
    match Ps.find? (fun P => decide (P.1 = v)) with
    | some P => P.2
    | none => [m + v]
  have hsome : ∀ v P, Ps.find? (fun P => decide (P.1 = v)) = some P →
      P ∈ Ps ∧ P.1 = v ∧ nodes v = P.2 ∧ ∀ a ∈ P.2, a < m := by
    intro v P hf
    have hP : P ∈ Ps := List.mem_of_find?_eq_some hf
    have hPv : P.1 = v := by simpa using List.find?_some hf
    have hok := hPok P hP
    simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact ⟨hP, hPv, by simp only [nodes, hf], hok.1.2⟩
  have hnone : ∀ v, Ps.find? (fun P => decide (P.1 = v)) = none →
      nodes v = [m + v] ∧ ∀ w, linked i.2.1 v w = false ∧ linked i.2.1 w v = false := by
    intro v hf
    have hno : ∀ P ∈ Ps, P.1 ≠ v := fun P hP h => by
      have := List.find?_eq_none.1 hf P hP
      simp [h] at this
    have hcv : ∀ e ∈ i.2.1, e.1 ≠ v ∧ e.2.1 ≠ v := by
      intro e he
      have hc := hcov e he
      simp only [covered, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨P, hP, hP1⟩, ⟨Q, hQ, hQ1⟩⟩ := hc
      exact ⟨fun h => hno P hP (hP1.trans h), fun h => hno Q hQ (hQ1.trans h)⟩
    refine ⟨by simp only [nodes, hf], fun w => ⟨?_, ?_⟩⟩
    · simp only [linked, List.any_eq_false, Bool.or_eq_true, decide_eq_true_eq, not_or,
        not_and]
      intro e he
      exact ⟨fun h => absurd h (hcv e he).1, fun _ h => absurd h (hcv e he).2⟩
    · simp only [linked, List.any_eq_false, Bool.or_eq_true, decide_eq_true_eq, not_or,
        not_and]
      intro e he
      exact ⟨fun _ h => absurd h (hcv e he).2, fun h => absurd h (hcv e he).1⟩
  have hbound : ∀ v < n, ∀ a ∈ nodes v, a < m ∨ a = m + v := by
    intro v hv a ha
    cases hf : Ps.find? (fun P => decide (P.1 = v)) with
    | none =>
      rw [(hnone v hf).1, List.mem_singleton] at ha
      exact Or.inr ha
    | some P =>
      obtain ⟨-, -, he, hlt⟩ := hsome v P hf
      rw [he] at ha
      exact Or.inl (hlt a ha)
  have hL : ∀ v : Fin n, ∃ L : List (Fin (m + n)), L ≠ [] ∧ L.IsChain T.Adj ∧ L.Nodup ∧
      ∀ w : Fin (m + n), w ∈ L ↔ w.val ∈ nodes v := by
    intro v
    cases hf : Ps.find? (fun P => decide (P.1 = v.val)) with
    | none =>
      refine ⟨[⟨m + v.val, by omega⟩], by simp, List.isChain_singleton _,
        List.nodup_singleton _, fun w => ?_⟩
      rw [(hnone v.val hf).1, List.mem_singleton, List.mem_singleton]
      exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    | some P =>
      obtain ⟨hP, -, he, hlt⟩ := hsome v.val P hf
      have hok := hPok P hP
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hok
      obtain ⟨⟨hnd, -⟩, hlen, hch⟩ := hok
      have hne : P.2 ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      let L : List (Fin (m + n)) := P.2.pmap (fun a (h : a < m) => ⟨a, by omega⟩) hlt
      refine ⟨L, by simp [L, hne], ?_, hnd.pmap fun a b _ _ h => by simpa using h, fun w => ?_⟩
      · refine List.isChain_pmap_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true)
          (fun a b ha hb hab => hadj a b _ _ (hab.resolve_left (ne_of_lt hb))) ?_ hlt
        exact isChain_of_zip hne fun q hq => hch q hq
      · rw [he]
        simp only [L, List.mem_pmap]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro h
          exact ⟨w.val, h, rfl⟩
  choose L hLne hLchain hLnd hLmem using hL
  refine ⟨m + n, T, hT, fun v => (L v).toFinset, fun v => ⟨_, _,
    SimpleGraph.Walk.ofSupport (L v) (hLne v) (hLchain v), ?_, ?_⟩, fun u v huv => ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
    exact hLnd v
  · rw [SimpleGraph.Walk.support_ofSupport]
  · -- Both sides say that the node lists of `u` and `v` meet.
    have hmeet : ((L u).toFinset ∩ (L v).toFinset).Nonempty ↔
        ∃ a, a ∈ nodes u ∧ a ∈ nodes v := by
      simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset, hLmem]
      constructor
      · rintro ⟨w, hwu, hwv⟩
        exact ⟨w.val, hwu, hwv⟩
      · rintro ⟨a, hau, hav⟩
        have ha : a < m + n := by
          rcases hbound u u.2 a hau with h | h <;> omega
        exact ⟨⟨a, ha⟩, hau, hav⟩
    rw [hmeet, graph_adj, and_iff_right huv]
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    cases hfu : Ps.find? (fun P => decide (P.1 = u.val)) with
    | none =>
      rw [(hnone u.val hfu).2 v.val |>.1, (hnone u.val hfu).1]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and, List.mem_singleton]
      rintro a rfl hav
      rcases hbound v v.2 _ hav with h | h <;> omega
    | some P =>
      cases hfv : Ps.find? (fun P => decide (P.1 = v.val)) with
      | none =>
        rw [(hnone v.val hfv).2 u.val |>.2, (hnone v.val hfv).1]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and, List.mem_singleton]
        rintro a hau rfl
        rcases hbound u u.2 _ hau with h | h <;> omega
      | some Q =>
        obtain ⟨hP, hPu, hPe, -⟩ := hsome u.val P hfu
        obtain ⟨hQ, hQv, hQe, -⟩ := hsome v.val Q hfv
        have hc := hcell P hP Q hQ
        simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hPu, hQv] at hc
        rw [hc.resolve_left huv', hPe, hQe]
        simp only [meets, List.any_eq_true, List.contains_iff_mem]

/-- **Completeness.** A well-formed instance has a passing model of at most
`2000 (|x| + 1)³` bits on an encoding `x`. -/
private theorem check_complete {x : List Bool} {i : SteinerTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 2000 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨hst, hunit, hupg, hn, hK⟩ := hw
  set n := i.1
  set es := i.2.1
  -- The vertex `0` and the ends of the edges.
  let vs : List ℕ := (0 :: (es.map (·.1) ++ es.map (·.2.1))).dedup
  have hvsnd : vs.Nodup := List.nodup_dedup _
  have hvsmem : ∀ a, a ∈ vs ↔ a = 0 ∨ (∃ e ∈ es, e.1 = a) ∨ ∃ e ∈ es, e.2.1 = a := by
    intro a
    simp only [vs, List.mem_dedup, List.mem_cons, List.mem_append, List.mem_map]
  have hvslt : ∀ a ∈ vs, a < n := by
    intro a ha
    rcases (hvsmem a).1 ha with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hn
    · exact (hst.2.1 e he).1
    · exact (hst.2.1 e he).2.1
  set k := vs.length
  have hk : 0 < k := List.length_pos_of_mem ((hvsmem 0).2 (Or.inl rfl))
  let f : Fin k → Fin n := fun a => ⟨vs[a], hvslt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := fun a b h => Fin.ext
    ((List.Nodup.getElem_inj_iff hvsnd).1 (congrArg Fin.val h))
  let G := SteinerTree.Graph i es
  have hupg' : DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (G.comap f) := by
    obtain ⟨m, T, hT, P, hp, hG⟩ := hupg
    exact ⟨m, T, hT, fun a => P (f a), fun a => hp (f a), fun a b hab => by
      rw [SimpleGraph.comap_adj]
      exact hG _ _ (hf.ne hab)⟩
  obtain ⟨m, hm4, T₀, hT₀, P, hp, hG⟩ := exists_small_host hk hupg'
  choose a b p hpath hsupp using hp
  have : Nonempty (Fin m) := hT₀.connected.nonempty
  have hm : 0 < m := Fin.pos_iff_nonempty.2 this
  let r : Fin m := ⟨0, hm⟩
  have hex : ∀ w : Fin m, w ≠ r → ∃ q, T₀.Adj w q ∧ T₀.dist r q + 1 = T₀.dist r w :=
    fun w hw => SimpleGraph.exists_parent hT₀.connected hw
  let par : Fin m → Fin m := fun w => if hw : w = r then r else Classical.choose (hex w hw)
  have hpar : ∀ w, w ≠ r → T₀.Adj w (par w) ∧ T₀.dist r (par w) + 1 = T₀.dist r w := by
    intro w hw
    simp only [par, hw, ↓reduceDIte]
    exact Classical.choose_spec (hex w hw)
  let dep : Fin m → ℕ := fun w => T₀.dist r w
  have hdep : ∀ w, w ≠ r → dep (par w) < dep w := fun w hw => by
    have := (hpar w hw).2
    simp only [dep]
    omega
  let Trec := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hTrec : Trec.IsTree := isTree_of_parent r par dep hdep
  have hle : Trec ≤ T₀ := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hpar u hu).1
    · exact (hpar v hv).1.symm
  have hge : T₀ ≤ Trec := (SimpleGraph.isTree_iff_minimal_connected.1 hT₀).2 hTrec.connected hle
  -- The model.
  let R : List NRec := (List.finRange m).map fun w : Fin m => (w.val, dep w, (par w).val)
  let L : Fin k → List ℕ := fun v => (p v).support.map Fin.val
  let Ps : List PRec := (List.finRange k).map fun v : Fin k => ((f v).val, L v)
  refine ⟨(m, R, Ps), ?_, ?_⟩
  · have hRkeys : R.map (·.1) = List.range m := by
      simp only [R, List.map_map, Function.comp_def]
      exact List.map_coe_finRange_eq_range
    have hmemR : ∀ w : Fin m, (w.val, dep w, (par w).val) ∈ R := fun w =>
      List.mem_map.2 ⟨w, List.mem_finRange w, rfl⟩
    have htree : ∀ u v : Fin m, T₀.Adj u v → treeAdj R u v = true := by
      intro u v huv
      have h := hge huv
      rw [SimpleGraph.fromRel_adj] at h
      simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      rcases h.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨_, hmemR u, fun h => hu (Fin.ext h), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hmemR v, fun h => hv (Fin.ext h), Or.inr ⟨rfl, rfl⟩⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hn, hK⟩, hunit⟩, by simp [R]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine ascending_iff.2 ⟨by simp [R, hm.ne'], ?_, ?_⟩
      · rw [hRkeys]
        exact List.pairwise_lt_range
      · intro ρ hρ
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
        exact w.2
    · intro ρ hρ
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
      by_cases hw : w = r
      · exact Or.inl (by rw [hw])
      · exact Or.inr ⟨_, hmemR (par w), rfl, hdep w hw⟩
    · intro P' hP'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP'
      have hLne : L v ≠ [] := by simp [L]
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact (hpath v).support_nodup.map Fin.val_injective
      · intro a ha
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
        exact w.2
      · have := List.length_pos_of_ne_nil hLne
        simp only [List.length_append, List.length_tail, List.length_singleton]
        omega
      · refine zip_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true) hLne ?_
        refine List.isChain_append.2 ⟨?_, .singleton _, fun _ _ _ hy => Or.inl ?_⟩
        · rw [List.isChain_map]
          exact (p v).isChain_adj_support.imp fun u w huw => Or.inr (htree u w huw)
        · simpa using hy.symm
    · intro P' hP' Q' hQ'
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hP'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hQ'
      simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      by_cases huv : (f u).val = (f v).val
      · exact Or.inl huv
      have huv' : u ≠ v := fun h => huv (by rw [h])
      refine Or.inr (Bool.eq_iff_iff.2 ?_)
      rw [← (graph_adj (i := i) (es := es) (u := f u) (v := f v)).trans
        (and_iff_right (fun h => huv (congrArg Fin.val h))), ← SimpleGraph.comap_adj (f := f),
        hG u v huv']
      simp only [meets, List.any_eq_true, List.contains_iff_mem, L, List.mem_map,
        Finset.Nonempty, Finset.mem_inter, ← hsupp, List.mem_toFinset]
      constructor
      · rintro ⟨w, hwu, hwv⟩
        exact ⟨_, ⟨w, hwu, rfl⟩, ⟨w, hwv, rfl⟩⟩
      · rintro ⟨_, ⟨w, hwu, rfl⟩, ⟨w', hwv, he⟩⟩
        exact ⟨w, hwu, Fin.ext he ▸ hwv⟩
    · intro e he
      have hrec : ∀ c ∈ vs, covered Ps c = true := by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        simp only [covered, List.any_eq_true, decide_eq_true_eq]
        exact ⟨((f ⟨j, hj⟩).val, L ⟨j, hj⟩), List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩,
          rfl⟩
      exact ⟨hrec _ ((hvsmem _).2 (Or.inr (Or.inl ⟨e, he, rfl⟩))),
        hrec _ ((hvsmem _).2 (Or.inr (Or.inr ⟨e, he, rfl⟩)))⟩
  · -- The size of the model.
    have hsize : n.size ≤ x.length + 1 ∧ es.length ≤ x.length := by
      obtain ⟨n', es', ts', K'⟩ := i
      obtain ⟨a', b', rfl, ha', hb'⟩ := decoded_pair_parts hx
      obtain ⟨c', d', rfl, hc', -⟩ := decoded_pair_parts hb'
      have hn' := MaximumWeightConnectedSubgraph.size_decodeNat_le a'
      rw [Option.some.inj ha'] at hn'
      have := decoded_list_length_le hc'
      simp only [List.length_append, length_delimit]
      exact ⟨by simp only [n]; omega, by simp only [es]; omega⟩
    obtain ⟨hnsize, hes⟩ := hsize
    set N := x.length
    have hkN : k ≤ 2 * N + 1 := by
      have h1 : vs.length ≤ (0 :: (es.map (·.1) ++ es.map (·.2.1))).length :=
        (List.dedup_sublist _).length_le
      simp only [List.length_cons, List.length_append, List.length_map] at h1
      change vs.length ≤ 2 * N + 1
      omega
    have hm8 : m ≤ 8 * N + 4 := by omega
    have hsz : ∀ a k : ℕ, a < k → a.size ≤ k := fun a k ha =>
      Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
    have hdist : ∀ w : Fin m, dep w < m := fun w => by
      obtain ⟨q', hq', hlen⟩ := hT₀.connected.exists_path_of_dist r w
      have := hq'.length_lt
      simp only [dep]
      rw [← hlen]
      simpa using this
    have h₂ : (bitEncode m).length ≤ m := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    have h₃ : (bitEncode R).length ≤ R.length * (2 * (5 * m + 2) + 1) := by
      refine MaximumLeafSpanningTree.length_encode_list_le R fun ρ hρ => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      exact length_encode_nrec_le _ w.2 (hdist w) (par w).2
    have h₄ : (bitEncode Ps).length ≤
        Ps.length * (2 * (2 * (N + 1) + 1 + m * (2 * m + 1)) + 1) := by
      refine MaximumLeafSpanningTree.length_encode_list_le Ps fun P' hP' => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hP'
      have hL := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le (L v) m
        (by
          have := ((hpath v).support_nodup).length_le_card
          simpa [L] using this)
        (fun a ha => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
          exact w.2)
      change (delimit (bitEncode (f v).val) ++ bitEncode (L v)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have := (Nat.size_le_size (f v).2.le).trans hnsize
      omega
    have hRl : R.length = m := by simp [R]
    have hPl : Ps.length = k := by simp [Ps]
    rw [hRl] at h₃
    rw [hPl] at h₄
    change (delimit (bitEncode m) ++ (delimit (bitEncode R) ++ bitEncode Ps)).length ≤ _
    simp only [List.length_append, length_delimit]
    have e₃ : (bitEncode R).length ≤ 640 * (N * N) + 680 * N + 180 :=
      calc (bitEncode R).length ≤ m * (2 * (5 * m + 2) + 1) := h₃
        _ ≤ (8 * N + 4) * (2 * (5 * (8 * N + 4) + 2) + 1) := Nat.mul_le_mul hm8 (by omega)
        _ = 640 * (N * N) + 680 * N + 180 := by ring
    have e₄' : m * (2 * m + 1) ≤ (8 * N + 4) * (2 * (8 * N + 4) + 1) :=
      Nat.mul_le_mul hm8 (by omega)
    have e₄ : (bitEncode Ps).length ≤ 512 * (N * N * N) + 808 * (N * N) + 434 * N + 79 :=
      calc (bitEncode Ps).length ≤ k * (2 * (2 * (N + 1) + 1 + m * (2 * m + 1)) + 1) := h₄
        _ ≤ (2 * N + 1) * (2 * (2 * (N + 1) + 1 + (8 * N + 4) * (2 * (8 * N + 4) + 1)) + 1) :=
          Nat.mul_le_mul hkN (by omega)
        _ = 512 * (N * N * N) + 808 * (N * N) + 434 * N + 79 := by ring
    have hcube : 2000 * (N + 1) ^ 3 = 2000 * (N * N * N) + 6000 * (N * N) + 6000 * N + 2000 := by
      ring
    rw [hcube]
    have := h₂.trans hm8
    nlinarith

/-! ### The check on raw bit strings -/

open MaximumLeafSpanningTree (keyLtRaw)
open ClosureCertificatesRaw (natMemRaw polyNatMemRaw)

/-- The raw edge `e` has weight `1`. -/
private def unitRaw (_c e : Bits) : Bool := decide (decodeNat (afterFrame (afterFrame e)) = 1)

/-- The raw edge `e` joins the raw numbers `a` and `b`, read on `delimit (delimit a ++ b) ++ e`. -/
private def joinRaw (ab e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
      decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (afterFrame ab)) ||
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
      decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame ab))

/-- `linked` on a raw edge list and raw numbers. -/
private def linkedRaw (E a b : Bits) : Bool := anyF joinRaw (delimit a ++ b) E

/-- `cellOk` on raw path records, read on `delimit (delimit E ++ P) ++ Q`. -/
private def cellRaw (c Q : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame Q)) ||
    (linkedRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame Q) ==
      meetsRaw (afterFrame (afterFrame c)) (afterFrame Q))

/-- `cellOk` against every raw path record, read on `delimit (delimit E ++ Ps) ++ P`. -/
private def rowRaw (c P : Bits) : Bool := allF cellRaw (delimit (firstFrame c) ++ P) (afterFrame c)

/-- The raw path record `P` belongs to the raw number `a`, read on `delimit a ++ P`. -/
private def keyRaw (a P : Bits) : Bool := decide (decodeNat (firstFrame P) = decodeNat a)

/-- Both ends of the raw edge `e` have a raw path record in `Ps`, read on `delimit Ps ++ e`. -/
private def coverRaw (Ps e : Bits) : Bool :=
  anyF keyRaw (firstFrame e) Ps && anyF keyRaw (firstFrame (afterFrame e)) Ps

/-- The check on the raw fields `N`, `E`, `K` of an instance and `M`, `R`, `P` of a model. -/
private def fields (N E K M R P : Bits) : Bool :=
  decide (decodeNat [] < decodeNat N) && decide (decodeNat [] < decodeNat K) &&
    allF unitRaw [] E &&
    frameCountEq M R && all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit M ++ [false])) &&
    allF recOkRaw R R && allF pathOkRaw (delimit M ++ R) P &&
    allF rowRaw (delimit E ++ P) P && allF coverRaw P E

/-- **The verifier of the model.** The instance and the model decode, and the check passes on the
raw fields `N`, `E`, `K` of the instance and `M`, `R`, `P` of the model. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := SteinerTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame (afterFrame q.1)))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

/-! ### The raw check reads the decoded instance -/

private theorem linkedRaw_eq {Ew : Bits} {es : Edges} (hE : bitDecode Ew = some es)
    (a b : Bits) : linkedRaw Ew a b = linked es (decodeNat a) (decodeNat b) := by
  rw [linkedRaw, linked, anyF_decode hE]
  intro ew e he
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨h₂₁, -⟩ := decode_pair_fields h₂
  simp only [joinRaw, Option.some.inj h₁, Option.some.inj h₂₁, firstFrame_delimit,
    afterFrame_delimit, Bool.decide_and]

private theorem rowRaw_eq {Ew Pw Qw : Bits} {es : Edges} {Ps : List PRec} {P : PRec}
    (hE : bitDecode Ew = some es) (hPs : bitDecode Pw = some Ps) (hP : bitDecode Qw = some P) :
    rowRaw (delimit Ew ++ Pw) Qw = Ps.all (cellOk es P) := by
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit, allF_decode hPs]
  intro x Q hx
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hP
  obtain ⟨g₁, g₂⟩ := decode_pair_fields hx
  simp only [cellRaw, firstFrame_delimit, afterFrame_delimit, linkedRaw_eq hE,
    meetsRaw_eq h₂ g₂, Option.some.inj h₁, Option.some.inj g₁, cellOk]

private theorem coverRaw_eq {Pw ew : Bits} {Ps : List PRec} {e : ℕ × ℕ × ℕ}
    (hPs : bitDecode Pw = some Ps) (he : bitDecode ew = some e) :
    coverRaw Pw ew = (covered Ps e.1 && covered Ps e.2.1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨h₂₁, -⟩ := decode_pair_fields h₂
  have hk : ∀ (aw : Bits) (a : ℕ), decodeNat aw = a → anyF keyRaw aw Pw = covered Ps a := by
    intro aw a ha
    rw [covered, anyF_decode hPs]
    intro x Q hx
    simp only [keyRaw, Option.some.inj (decode_pair_fields hx).1, ha]
  rw [coverRaw, hk _ _ (Option.some.inj h₁), hk _ _ (Option.some.inj h₂₁)]

/-- On a decoded instance and model the verifier computes `check`. -/
private theorem verify_of_decode {x w : Bits} {i : SteinerTreeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, ts, K⟩ := i
  obtain ⟨m, R, Ps⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨-, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hR, hP⟩ := decode_pair_fields hw₁
  have hzero : decodeNat [] = 0 := rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [fields, hzero, Option.some.inj hN, Option.some.inj hK,
    allF_decode hE (Q := fun e => decide (e.2.2 = 1)) (fun ew e he => by
      simp only [unitRaw, Option.some.inj (decode_pair_fields (decode_pair_fields he).2).2]),
    frameCountEq_decode hR, ascRaw_eq hR (decode_nrecSentinel _),
    allF_decode hR (Q := recOk R) (fun ρw ρ hρ => recOkRaw_eq hR hρ),
    allF_decode hP (Q := pathOk m R) (fun Pw P hPw => pathOkRaw_eq hM hR hPw),
    allF_decode hP (Q := fun P => Ps.all (cellOk es P)) (fun Pw P hPw => rowRaw_eq hE hP hPw),
    allF_decode hE (Q := fun e => covered Ps e.1 && covered Ps e.2.1)
      (fun ew e he => coverRaw_eq hP he), Option.some.inj hM]
  rfl

/-! ### The verifier is polynomial-time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair unframeBits
  polyBlocks unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize
  polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyLinked {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => linkedRaw (E s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJoin : IsPolyTime fun s => joinRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq ((hA.comp hA).comp hF) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq ((hA.comp hA).comp hF) (hF.comp hF)))
  exact polyAnyF hJoin (polyPack ha hb) hE

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMem : IsPolyTime fun s => natMemRaw (firstFrame s) (afterFrame s) := polyNatMemRaw hF hA
  have hCell : IsPolyTime fun s => cellRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF))
      (combine (· == ·) (polyLinked (hF.comp hF) ((hF.comp hA).comp hF) (hA.comp hF))
        (polyAnyF hMem (hA.comp hA) ((hF.comp hA).comp hA)))
  exact polyAllF hCell (polyPack (hF.comp hF) hA) (hF.comp hA)

private theorem polyCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hKey : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  exact combine Bool.and (polyAnyF hKey (hA.comp hF) hF)
    (polyAnyF hKey ((hA.comp hA).comp hF) hF)

/-- The check on raw fields is polynomial-time. -/
private theorem polyFields {N E K M R P : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hM : IsPolyTime M) (hR : IsPolyTime R)
    (hP : IsPolyTime P) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (M s) (R s) (P s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hKey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hUnit : IsPolyTime fun s => unitRaw (firstFrame s) (afterFrame s) :=
    polyNatEq ((hA.comp hA).comp hA) (polyConst (bitEncode (1 : ℕ)))
  have g₁ := polyNatLt (polyConst []) hN
  have g₂ := polyNatLt (polyConst []) hK
  have g₃ := polyAllF hUnit (polyConst []) hE
  have g₄ := polyFrameCountEq hM hR
  have g₅ := polyAll2 hKey (polyConst []) hR
    (polyAppend (hR.comp hA) ((polyPack hM (polyConst [false])).comp polyDelimit))
  have g₆ := polyAllF polyRecOk hR hR
  have g₇ := polyAllF polyPathOk (polyPack hM hR) hP
  have g₈ := polyAllF polyRow (polyPack hE hP) hP
  have g₉ := polyAllF polyCover hP hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and g₁ g₂) g₃) g₄) g₅)
      g₆) g₇) g₈) g₉

/-- The verifier of the model is polynomial-time. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have htrip := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hinst : PolyDecodable SteinerTreeInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list htrip) (polyDecodable_prod hl hn))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list htrip)
      (polyDecodable_list (polyDecodable_prod hn hl)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyFields (hX.comp hF) ((hX.comp hA).comp hF) (((hX.comp hA).comp hA).comp hA)
      (hW.comp hF) ((hW.comp hA).comp hF) ((hW.comp hA).comp hA))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeUndirectedPathGraphs_mem_NP :
    steinerTreeUndirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hpV⟩ := SteinerTree.steinerTree_mem_NP
  -- A certificate is a STEINER TREE certificate within the bound `p`, followed by a model.
  let Q : Bits × Bits → Bool := fun q =>
    decide ((firstFrame q.2).length ≤ p.eval q.1.length) && V (q.1, firstFrame q.2) &&
      verify (q.1, afterFrame q.2)
  refine ⟨2 * p + Polynomial.C 2000 * (Polynomial.X + 1) ^ 3 + 1, Q, ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    have hX := hF.comp hu
    have hW := hA.comp hu
    have h₁ := (polyPair (hX.comp (polySize p)) (hW.comp hF)).comp polyLengthLe
    have h₂ := (polyPair hX (hW.comp hF)).comp hV
    have h₃ := (polyPair hX (hW.comp hA)).comp polyVerify
    refine polyFromRaw (combine Bool.and (combine Bool.and h₁ h₂) h₃) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, List.length_replicate, Q]
  · cases hx : bitDecode (α := SteinerTreeInstance) x with
    | none =>
      simp only [steinerTreeUndirectedPathGraphsDec, hx, Bool.false_eq_true, false_iff,
        not_exists, not_and]
      intro w _ hq
      simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hq
      have hst := (hpV x).2 ⟨_, hq.1.1, hq.1.2⟩
      simp [SteinerTree.steinerTreeDec, hx] at hst
    | some i =>
      simp only [steinerTreeUndirectedPathGraphsDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hf⟩
        have hst : SteinerTree.steinerTreeDec x = true := by
          simp [SteinerTree.steinerTreeDec, hx, hw.1, hf]
        obtain ⟨w₁, hw₁, hv₁⟩ := (hpV x).1 hst
        obtain ⟨c, hc, hlen⟩ := check_complete hx hw
        refine ⟨delimit w₁ ++ bitEncode c, ?_, ?_⟩
        · simp only [List.length_append, length_delimit, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one]
          omega
        · simp only [Q, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
            decide_eq_true_eq, verify_of_decode hx (bitDecode_bitEncode c)]
          exact ⟨⟨hw₁, hv₁⟩, hc⟩
      · rintro ⟨w, -, hq⟩
        simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨⟨hlen, hv₁⟩, hv₂⟩ := hq
        have hst := (hpV x).2 ⟨_, hlen, hv₁⟩
        simp only [SteinerTree.steinerTreeDec, hx, decide_eq_true_eq] at hst
        obtain ⟨hwf, hfeas⟩ := hst
        cases hw : bitDecode (α := Certificate) (afterFrame w) with
        | none => simp [verify, hw] at hv₂
        | some c =>
          rw [verify_of_decode hx hw] at hv₂
          obtain ⟨hunit, hupg, hn, hK⟩ := check_sound hv₂
          exact ⟨⟨hwf, hunit, hupg, hn, hK⟩, hfeas⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
