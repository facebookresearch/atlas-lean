/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.GameTheory.SpragueGrundyValues
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-!
# Degree-parity vertex deletion

**Two parity rules for vertex deletion.**
In a finite simple undirected graph, either player may delete one vertex of the prescribed
current degree parity. With the even rule the nimber is the vertex count modulo two. With
the odd rule on a bipartite graph it is the edge count modulo two. The game uses normal play;
no move removes just an edge, and isolated vertices count as vertices of degree zero.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §1.1, Theorem 2 (credited to P. Ottaway, Theorem 3.1.3),
and §2.1, Theorem 6 (Krüger's bipartite result).
-/

@[expose] public section

namespace MathlibExt.GameTheory.DegreeParityRemoval

open Finset SimpleGraph MetaMathlibExt MetaMathlibExt.SpragueGrundy

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Delete one vertex of the prescribed current degree parity.**
Let $G$ be a simple undirected graph on any vertex type $V$, with decidable equality and
adjacency, and $S\subseteq V$ a finite starting set. The vertices still present in a position
$T\subseteq V$ span the induced graph $G[T]$. A move by either player removes exactly one
$v\in T$, with odd degree in $G[T]$ if the Boolean flag is true and even degree otherwise.
The graph then induced on $T\setminus\{v\}$ retains precisely the edges between survivors.
The player without a move loses.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §1.1, pp. 2–3, for the deletion rules. -/
abbrev game (oddRule : Bool) (S : Finset V) : ImpartialGame where
  Pos := Finset V
  eqDec := inferInstance
  moves T := (T.attach.filter (fun v => (G.induce (T : Set V)).degree v % 2 = oddRule.toNat)).image
    (fun v => T.erase v.val)
  rank := Finset.card
  rank_lt := by
    intro T U h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact card_erase_lt_of_mem v.property
  start := S

private theorem option (oddRule : Bool) (S U : Finset V) : U ∈ (game G oddRule S).moves S ↔
    ∃ v : S, (G.induce (S : Set V)).degree v % 2 = oddRule.toNat ∧ S.erase v.val = U := by
  simp [game]

-- A mex argument for both rules: every option has the opposite bit, and the bit one is
-- never terminal. Thus the proposed nimber is not just an outcome label.
private theorem parity_mex (oddRule : Bool) (count : Finset V → ℕ)
    (flip : ∀ S U, U ∈ (game G oddRule S).moves S → count U % 2 ≠ count S % 2)
    (exists_move : ∀ S, count S % 2 = 1 → ∃ U, U ∈ (game G oddRule S).moves S) (S : Finset V) :
    SpragueGrundy.Equiv (game G oddRule S) (nimHeap (count S % 2)) := by
  induction S using (measure Finset.card).wf.induction with
  | h S ih =>
    let H := game G oddRule S
    obtain ⟨k, hk⟩ := sprague_grundy H
    suffices k = count S % 2 by simpa only [← this] using hk
    obtain ⟨avoid, reach⟩ := spragueGrundyValue_eq_mex_options H k hk
    have val (U : Finset V) (hU : U ∈ H.moves S) :
        SpragueGrundy.Equiv {H with start := U} (nimHeap (count U % 2)) :=
      ih U (H.rank_lt S U hU)
    by_contra ne
    by_cases lt : k < count S % 2
    · obtain ⟨U, hU⟩ := exists_move S (by omega)
      have diff := flip S U hU
      have eq : count U % 2 = k := by omega
      exact avoid U hU (eq ▸ val U hU)
    · obtain ⟨U, hU, hu⟩ := reach (count S % 2) (by omega)
      exact flip S U hU ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (val U hU) _).mp hu).symm

-- Handshaking: if every vertex had odd degree then the set of odd vertices would be the
-- whole vertex type, which therefore could not have odd cardinality.
private theorem even_vertex {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : Fintype.card W % 2 = 1) : ∃ v, H.degree v % 2 = 0 := by
  classical
  by_contra! h
  have allOdd (v : W) : Odd (H.degree v) := Nat.odd_iff.mpr (by have := h v; omega)
  have hn := H.even_card_odd_degree_vertices
  have eq : (univ.filter fun v => Odd (H.degree v)) = univ :=
    filter_true_of_mem (fun v _ => allOdd v)
  rw [eq, card_univ, Nat.even_iff] at hn
  omega

/-- **Even-degree deletion: parity of the vertex count.**
For every simple undirected graph $G$ on a vertex type $V$ with decidable equality and
adjacency, and every finite remaining set $S\subseteq V$, let either player remove a vertex
whose current degree is even. Under normal play $G[S]$ is equivalent to a Nim heap of size
$|S|\bmod 2$. No bipartition or connectedness is assumed. In particular this counts all
isolated vertices, even when the edge set is empty.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §1.1, Theorem 2, p. 3, citing P. Ottaway's Theorem 3.1.3. -/
theorem even_degree_nimber (S : Finset V) :
    SpragueGrundy.Equiv (game G false S) (nimHeap (S.card % 2)) := by
  apply parity_mex G false Finset.card _ _ S
  · intro T U hU
    obtain ⟨v, _, rfl⟩ := (option G false T U).mp hU
    have := card_erase_of_mem v.property
    have := card_pos.mpr ⟨_, v.property⟩
    omega
  · intro T hT
    obtain ⟨v, hv⟩ := even_vertex (G.induce (T : Set V)) (by simpa using hT)
    exact ⟨_, (option G false T _).mpr ⟨v, hv, rfl⟩⟩

private abbrev edges (S : Finset V) := (G.induce (S : Set V)).edgeFinset.card

-- Deleting v from S, or first passing to G[S] and then deleting its vertex v, gives the
-- same induced graph up to the tautological relabeling of the surviving vertices.
private theorem edge_drop (S : Finset V) (v : S) :
    edges G (S.erase v.val) + (G.induce (S : Set V)).degree v = edges G S := by
  classical
  let H := G.induce (S : Set V)
  let iso : G.induce (↑(S.erase v.val) : Set V) ≃g H.induce ({v}ᶜ : Set S) :=
    { toFun := fun x => ⟨⟨x.val, (mem_erase.mp x.property).2⟩, by
        have hn := (mem_erase.mp x.property).1
        exact fun eq => hn (congrArg Subtype.val eq)⟩
      invFun := fun x => ⟨x.val.val, mem_erase.mpr ⟨fun eq => x.property (Subtype.ext eq),
        x.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hc := iso.card_edgeFinset_eq
  rw [H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet] at hc
  have le := card_le_card (H.incidenceFinset_subset v)
  rw [H.card_incidenceFinset_eq_degree] at le
  change #(G.induce (↑(S.erase v.val) : Set V)).edgeFinset + H.degree v = #H.edgeFinset
  rw [hc, Nat.sub_add_cancel le]

private theorem odd_vertex {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hb : H.IsBipartite) (hc : H.edgeFinset.card % 2 = 1) : ∃ v, H.degree v % 2 = 1 := by
  classical
  by_contra! h
  obtain ⟨s,t,hst⟩ := hb.exists_isBipartiteWith
  have part : H.IsBipartiteWith (s.toFinset : Set W) (t.toFinset : Set W) := by simpa using hst
  have evenSum := Finset.even_sum (s := s.toFinset) (fun v => H.degree v)
    (fun v _ => Nat.even_iff.mpr (by have := h v; omega))
  rw [H.isBipartiteWith_sum_degrees_eq_card_edges part, Nat.even_iff] at evenSum
  omega

/-- **Odd-degree deletion on a bipartite graph: parity of the edge count.**
Let $G$ be a bipartite simple undirected graph on a vertex type $V$ with decidable equality
and adjacency. For any finite remaining set $S\subseteq V$, a legal turn removes one vertex
of odd degree in $G[S]$. The normal-play nimber is $|E(G[S])|\bmod 2$.
This also covers disconnected graphs and the empty position; isolated vertices are never
eligible under this rule.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §2.1, Lemma 1 and Theorem 6, p. 5; the bipartition
argument for finding a legal move is given here. -/
theorem odd_degree_nimber (hb : G.IsBipartite) (S : Finset V) :
    SpragueGrundy.Equiv (game G true S) (nimHeap ((G.induce (S : Set V)).edgeFinset.card % 2)) := by
  apply parity_mex G true (edges G) _ _ S
  · intro T U hU
    obtain ⟨v,hv,rfl⟩ := (option G true T U).mp hU
    have := edge_drop G T v
    change (G.induce (T : Set V)).degree v % 2 = 1 at hv
    omega
  · intro T hT
    obtain ⟨v,hv⟩ := odd_vertex (G.induce (T : Set V))
      (Colorable.of_hom (SimpleGraph.Embedding.induce _).toHom hb) hT
    exact ⟨_, (option G true T _).mpr ⟨v,hv,rfl⟩⟩

/-- **The two nimbers from an intact finite graph.**
Let $V$ be a finite vertex type with decidable equality, and $G$ an undirected simple graph
on $V$ with decidable adjacency. With all vertices initially present the normal-play nimber
under even-degree deletion is $|V|\bmod 2$. If $G$ is bipartite, the nimber under odd-degree
deletion is $|E(G)|\bmod 2$. Both claims allow an empty graph and isolated vertices.

Source: O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1),
arXiv:1304.7997v1 (30 April 2013), §1.1, Theorem 2, p. 3 (after P. Ottaway), and §2.1,
Theorem 6, p. 5 (Krüger). -/
theorem nimbers_from_full_graph [Fintype V] :
    SpragueGrundy.Equiv (game G false univ) (nimHeap (Fintype.card V % 2)) ∧
      (G.IsBipartite →
        SpragueGrundy.Equiv (game G true univ) (nimHeap (G.edgeFinset.card % 2))) := by
  refine ⟨by simpa only [card_univ] using even_degree_nimber G univ, fun hb => ?_⟩
  have eq := G.card_edgeFinset_induce_of_support_subset (s := (↑(univ : Finset V) : Set V))
    (by simp)
  have ec : edges G (univ : Finset V) = G.edgeFinset.card := by
    simpa only [edges, SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
      using eq
  exact ec ▸ odd_degree_nimber G hb univ

end MathlibExt.GameTheory.DegreeParityRemoval
