/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# SAT reduces to TREEWIDTH OF COCOMPARABILITY GRAPHS

SAT reduces to TREEWIDTH OF CO-BIPARTITE GRAPHS (`satDec_polyManyOneRed_treewidthCoBipartite`). The
reduction from there is derived here. A graph is bipartite exactly when it is a comparability graph
without triangles (`isBipartite_iff`). So the co-bipartite graphs are the cocomparability graphs
without three pairwise non-adjacent vertices. The reduction keeps every input that encodes a graph
without such a triple, and sends all other inputs to the empty string, which encodes no instance.

The test for such a triple tries all of them. An instance writes its number of vertices in binary,
so a graph can have exponentially many vertices. If the edge list has length `m`, the test only uses
the first `2 m + 3` vertices. This does not change the answer. At most `2 m` vertices have an edge,
so if the graph has more than `2 m + 3` vertices, three of the first `2 m + 3` have none
(`triples_eq_nil_iff`).

For the underlying NP-hardness result:
H. L. Bodlaender, *A tourist guide through treewidth*, Acta Cybernetica 11 (1993), 1-21, Table 1;
S. Arnborg, D. G. Corneil and A. Proskurowski, *Complexity of finding embeddings in a k-tree*,
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024;
M. Habib and R. H. Möhring, *Treewidth of cocomparability graphs and a new order-theoretic
parameter*, Order 11 (1994), 47-60, doi:10.1007/BF01462229;
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, *Treewidth is NP-complete on cubic graphs*, Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031), Section 1 and Corollary 3.2.
-/

open Finset SimpleGraph

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Without triangles, no vertex of a comparability graph has both a smaller and a larger neighbor.
private theorem isBipartite_iff {V : Type*} {H : SimpleGraph V} :
    H.IsBipartite ↔ IsComparabilityGraph H ∧ H.CliqueFree 3 := by
  classical
  constructor
  · intro h
    refine ⟨?_, h.cliqueFree (by decide)⟩
    obtain ⟨c⟩ := h
    exact ⟨fun u v => H.Adj u v ∧ c u < c v,
      { irrefl := fun u h => h.1.ne rfl, trans := fun u v w h h' => by omega },
      fun u v => ⟨fun h => (lt_or_gt_of_ne (c.valid h)).imp (⟨h, ·⟩) (⟨h.symm, ·⟩),
        fun h => h.elim And.left fun h => h.1.symm⟩⟩
  · rintro ⟨⟨r, hr, h⟩, hf⟩
    have hrr (x y z) (hxy : r x y) : ¬r y z := fun hyz => hf {x, y, z} <| is3Clique_triple_iff.mpr
      ⟨(h _ _).mpr (.inl hxy), (h _ _).mpr (.inl (_root_.trans hxy hyz)), (h _ _).mpr (.inl hyz)⟩
    have c : H.Coloring Prop := .mk (fun v => ∃ u, r u v) fun {u v} huv => by
      have := h u v
      grind
    simpa using c.colorable

/-! ### Three pairwise non-adjacent vertices -/

section Triples

variable {i : TreewidthInstance}

-- The edges in both directions.
private def arcs (i : TreewidthInstance) : List (ℕ × ℕ) := i.2.1 ++ i.2.1.map Prod.swap

-- Whether `u` and `v` are distinct and not joined by an edge.
private def apart (i : TreewidthInstance) (u v : ℕ) : Bool := decide ((u, v) ∉ (u, u) :: arcs i)

-- The vertices that the test uses.
private def vertices (i : TreewidthInstance) : List ℕ :=
  List.range (min i.1 ((arcs i).length + 3))

-- The triples of pairwise non-adjacent vertices.
private def triples (i : TreewidthInstance) : List (ℕ × ℕ × ℕ) :=
  (vertices i).flatMap fun u => (vertices i).flatMap fun v => (vertices i).flatMap fun w =>
    if apart i u v && (apart i u w && apart i v w) then [(u, v, w)] else []

private theorem compl_adj_iff {u v : Fin i.1} : (Graph i)ᶜ.Adj u v ↔ apart i u v = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, compl_adj, fromRel_adj, apart, arcs]
  grind

private theorem triples_eq_nil_iff : triples i = [] ↔ (Graph i)ᶜ.CliqueFree 3 := by
  simp only [triples, List.flatMap_eq_nil_iff, ite_eq_right_iff, List.cons_ne_nil, imp_false,
    Bool.and_eq_true]
  constructor
  · intro h
    have hn : i.1 ≤ (arcs i).length + 3 := by
      -- Otherwise three of the vertices that the test uses have no edge.
      by_contra! hn
      let L := (arcs i).map Prod.fst
      have hc : 2 < (range (L.length + 3) \ L.toFinset).card := by
        have h₁ := le_card_sdiff L.toFinset (range (L.length + 3))
        have h₂ := L.toFinset_card_le
        rw [card_range] at h₁
        omega
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp hc
      have hm {x} (hx : x ∈ range (L.length + 3) \ L.toFinset) : x ∈ vertices i := by
        simp only [L, vertices, List.length_map, mem_sdiff, mem_range, List.mem_range] at hx ⊢
        omega
      refine h u (hm hu) v (hm hv) w (hm hw) ?_
      simp only [mem_sdiff, List.mem_toFinset, L, List.mem_map] at hu hv hw
      grind [apart]
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    have hm (x : Fin i.1) : x.val ∈ vertices i := List.mem_range.mpr (by omega)
    exact h u (hm u) v (hm v) w (hm w)
      ⟨compl_adj_iff.mp huv, compl_adj_iff.mp huw, compl_adj_iff.mp hvw⟩
  · intro hf u hu v hv w hw h
    have hlt {x} (hx : x ∈ vertices i) : x < i.1 :=
      (List.mem_range.mp hx).trans_le (min_le_left _ _)
    exact hf {⟨u, hlt hu⟩, ⟨v, hlt hv⟩, ⟨w, hlt hw⟩}
      (is3Clique_triple_iff.mpr (by simpa only [compl_adj_iff] using h))

private theorem polyTriples : PolyRaw triples := by
  have he : PolyRaw fun i : TreewidthInstance => i.2.1 := .snd_fst
  have ha : PolyRaw arcs :=
    .append he (.listMap (f := fun _ e => e.swap) he (.pair (.comp .snd .snd) (.comp .snd .fst)))
  have hV : PolyRaw vertices :=
    .range ((PolyRaw.fst.natSub (PolyRaw.fst.natSub ((ha.comp .length).natAdd (.const 3)))).congr
      fun _ => Nat.sub_sub_eq_min _ _) (2 * .X + 3) fun i => by
        have := PolyRaw.length_le_encode_list i.2.1
        simp [arcs, PolyRaw.encode_prod]
        omega
  have hA {α : Type} [MetaMathlibExt.BitstringEncoding α] {f : α → TreewidthInstance} {u v : α → ℕ}
      (hf : PolyRaw f) (hu : PolyRaw u) (hv : PolyRaw v) :
      PolyRaw fun a => apart (f a) (u a) (v a) := by
    have h := PolyRaw.listFlatMap
      (f := fun a e => if decide (e.1 = u a) && decide (e.2 = v a) then [e] else [])
      (.cons (hu.pair hu) (hf.comp ha)) (.ite (.boolOp and
        (((PolyRaw.comp .snd .fst).pair (.comp .fst hu)).comp .natEq)
        (((PolyRaw.comp .snd .snd).pair (.comp .fst hv)).comp .natEq)) (.singleton .snd) .nil)
    refine (((h.comp .length).pair (.const 0)).comp .natEq).congr fun a => ?_
    simp only [apart, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    grind
  have hi : PolyRaw fun q : ((TreewidthInstance × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    .comp (.comp .fst .fst) .fst
  have hu : PolyRaw fun q : ((TreewidthInstance × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    .comp (.comp .fst .fst) .snd
  have hv : PolyRaw fun q : ((TreewidthInstance × ℕ) × ℕ) × ℕ => q.1.2 := .comp .fst .snd
  exact .listFlatMap hV <| .listFlatMap (.comp .fst hV) <| .listFlatMap (.comp (.comp .fst .fst) hV)
    <| .ite (.boolOp and (hA hi hu hv) (.boolOp and (hA hi hu .snd) (hA hi hv .snd)))
      (.singleton (hu.pair (hv.pair .snd))) .nil

-- Whether a string encodes a graph without three pairwise non-adjacent vertices.
private theorem exists_test : ∃ t : List Bool → Bool, ComplexityTheory.IsPolyTime t ∧ ∀ x,
    t x = true ↔ ∃ i : TreewidthInstance, bitDecode x = some i ∧ (Graph i)ᶜ.CliqueFree 3 := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine ⟨_, PolyRaw.decodeElim
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (((polyTriples.comp .length).pair (.const 0)).comp .natEq) false, fun x => ?_⟩
  simp only [← triples_eq_nil_iff]
  cases bitDecode (α := TreewidthInstance) x <;> simp

end Triples

/-- **SAT reduces to TREEWIDTH OF COCOMPARABILITY GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender (1993), Table 1; Arnborg, Corneil and
Proskurowski (1987); Bodlaender et al. (2025), Corollary 3.2. -/
public theorem satDec_polyManyOneRed_treewidthCocomparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthCocomparabilityDec := by
  obtain ⟨t, ht, hiff⟩ := exists_test
  have key (x) : treewidthCoBipartiteDec x = true ↔
      t x = true ∧ treewidthCocomparabilityDec x = true := by
    rw [hiff, treewidthCoBipartiteDec, treewidthCocomparabilityDec]
    cases bitDecode (α := TreewidthInstance) x with
    | none => simp
    | some i =>
      simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
      rw [CoBipartiteWellFormed, CocomparabilityWellFormed, isBipartite_iff]
      tauto
  refine satDec_polyManyOneRed_treewidthCoBipartite.trans
    ⟨fun x => if t x then x else [], polyIte ht polyId (PHCollapse.polyConst []), fun x => ?_⟩
  have hnil : treewidthCocomparabilityDec [] = false := rfl
  rw [Bool.eq_iff_iff, key]
  cases h : t x <;> simp [h, hnil]

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
