/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# METRIC DIMENSION for split graphs belongs to NP

The verifier for `metricDimensionSplitGraphs_mem_NP` checks the decoded instance `(n, E, K)`
and two lists `C` and `S`. It checks that `E` describes a simple graph on `Fin n`, that
`0 < K ≤ n`, and that `S` has length at most `K`. Only labels below `n` count as vertices.
The verifier rejects `n` larger than the canonical input length and caps the vertex enumeration
at that length, since `n` is encoded in binary. This loses no connected graph: every vertex
other than zero occurs among the endpoints in `E`.

The vertices in `C` must form a clique, the remaining vertices must be independent, and each
remaining vertex must have a neighbor. Thus each such vertex has a neighbor in the clique, so
any two vertices are joined by a walk of length at most three. Conversely a connected split
graph admits such a clique (take the whole vertex set when `n = 1`). Equality, adjacency and
the existence of a common neighbor now distinguish distances zero through three. For each
pair of distinct vertices the verifier looks for a vertex in `S` at different distances from
them. A yes-instance has a polynomially short witness obtained by listing the clique and a
resolving set of size at most `K`. The shared theorem `mem_NP_of_polyRaw` handles decoding
and gives NP membership even when the input encoding is not canonical.

Source: derived here. For the problem statement: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61]
METRIC DIMENSION (not read; unverified); L. Epstein, A. Levin and G. J. Woeginger, "The (weighted)
metric dimension of graphs: hard and easy cases", Algorithmica 72 (2015), 1130-1171,
doi:10.1007/s00453-014-9896-2 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Connected split graphs have diameter at most 3 -/

private theorem connected_split_edist_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : G.IsClique (C : Set (Fin n)))
    (hI : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)))
    (hconn : ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v) (u v : Fin n) :
    G.edist u v ≤ 3 := by
  have clique_le_one : ∀ a ∈ C, ∀ b ∈ C, G.edist a b ≤ 1 := by
    intro a ha b hb
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases hab : a = b
    · exact Or.inr hab
    · exact Or.inl (hC ha hb hab)
  have nbr_in_C : ∀ x : Fin n, x ∉ C → ∃ c ∈ C, G.Adj x c := by
    intro x hx
    obtain ⟨c, hxc⟩ := hconn x hx
    by_cases hc : c ∈ C
    · exact ⟨c, hc, hxc⟩
    · exfalso
      have hx' : x ∈ ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by simp [hx]
      have hc' : c ∈ ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by simp [hc]
      exact hI hx' hc' hxc.ne hxc
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · exact (clique_le_one u hu v hv).trans (by decide)
  · obtain ⟨c, hc, hvc⟩ := nbr_in_C v hv
    calc G.edist u v ≤ G.edist u c + G.edist c v := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (clique_le_one u hu c hc)
        (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hvc.symm))
      _ ≤ 3 := by decide
  · obtain ⟨c, hc, huc⟩ := nbr_in_C u hu
    calc G.edist u v ≤ G.edist u c + G.edist c v := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huc))
        (clique_le_one c hc v hv)
      _ ≤ 3 := by decide
  · obtain ⟨c₁, hc₁, huc₁⟩ := nbr_in_C u hu
    obtain ⟨c₂, hc₂, hvc₂⟩ := nbr_in_C v hv
    calc G.edist u v ≤ G.edist u c₁ + G.edist c₁ v := SimpleGraph.edist_triangle
      _ ≤ G.edist u c₁ + (G.edist c₁ c₂ + G.edist c₂ v) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huc₁))
        (add_le_add (clique_le_one c₁ hc₁ c₂ hc₂)
          (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hvc₂.symm)))
      _ = 3 := by decide

private theorem connected_of_split {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : G.IsClique (C : Set (Fin n)))
    (hI : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)))
    (hconn : ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => SimpleGraph.reachable_of_edist_ne_top ?_⟩
  exact ne_of_lt (lt_of_le_of_lt (connected_split_edist_le_three hC hI hconn u v) (by decide))

private theorem dist_eq_iff_of_edist_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hd : ∀ x y : Fin n, G.edist x y ≤ 3) (u w v : Fin n) :
    G.dist u w = G.dist w v ↔
      ((u = w ↔ w = v) ∧ (G.Adj u w ↔ G.Adj w v) ∧
        ((u ≠ w ∧ ¬ G.Adj u w ∧ ∃ z, G.Adj u z ∧ G.Adj z w) ↔
          (w ≠ v ∧ ¬ G.Adj w v ∧ ∃ z, G.Adj w z ∧ G.Adj z v))) := by
  have char (x y : Fin n) :
      G.dist x y ≤ 3 ∧ (G.dist x y = 0 ↔ x = y) ∧ (G.dist x y = 1 ↔ G.Adj x y) ∧
        (G.dist x y = 2 ↔ x ≠ y ∧ ¬ G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj z y) := by
    have hc : (G.dist x y : ℕ∞) = G.edist x y := (hconn x y).coe_dist_eq_edist
    refine ⟨?_, ?_, SimpleGraph.dist_eq_one_iff_adj, ?_⟩
    · exact_mod_cast hc.le.trans (hd x y)
    · rw [← Nat.cast_inj (R := ℕ∞), hc, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    · rw [← Nat.cast_inj (R := ℕ∞), hc, show ((2 : ℕ) : ℕ∞) = 2 from rfl,
        SimpleGraph.edist_eq_two_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨z, hz⟩
        rw [SimpleGraph.mem_commonNeighbors] at hz
        exact ⟨z, hz.1, hz.2.symm⟩
      · rintro ⟨z, hxz, hzy⟩
        exact ⟨z, by rw [SimpleGraph.mem_commonNeighbors]; exact ⟨hxz, hzy.symm⟩⟩
  obtain ⟨hle₁, h0₁, h1₁, h2₁⟩ := char u w
  obtain ⟨hle₂, h0₂, h1₂, h2₂⟩ := char w v
  rw [← h2₁, ← h2₂, ← h0₁, ← h0₂, ← h1₁, ← h1₂]
  omega

private theorem split_connected_witness {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hsplit : ∃ C : Finset (Fin n), G.IsClique (C : Set (Fin n)) ∧
      G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n))) :
    ∃ C : Finset (Fin n), G.IsClique (C : Set (Fin n)) ∧
      G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v := by
  by_cases hn : n = 1
  · subst hn
    refine ⟨Finset.univ, ?_, ?_, fun u hu => (hu (Finset.mem_univ u)).elim⟩
    · intro x _ y _ hxy
      exact (hxy (Subsingleton.elim x y)).elim
    · intro x hx
      exact ((Finset.mem_compl.mp (Finset.mem_coe.mp hx)) (Finset.mem_univ x)).elim
  · obtain ⟨C, hC, hI⟩ := hsplit
    refine ⟨C, hC, hI, fun u _ => ?_⟩
    have hpos : 0 < n := Fin.pos u
    have h2 : 2 ≤ n := by omega
    let other : Fin n := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, hpos⟩
    have hne : u ≠ other := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [other] at hv
      split_ifs at hv with h0
      · simp only at hv; omega
      · simp only at hv; omega
    exact (hconn u other).nonempty_neighborSet_left hne

/-! ### Checks on the decoded graph and two vertex lists -/

private abbrev Input := ℕ × List (ℕ × ℕ) × ℕ

-- Cap the enumeration even on malformed inputs, where the binary vertex count can be huge.
private def vertices (i : Input) : List ℕ :=
  List.range (min i.1 (bitEncode i).length)

private theorem vertex_bound {n K : ℕ} {es : List (ℕ × ℕ)} (h : (edgeGraph n es).Connected) :
    n ≤ (bitEncode (n, es, K)).length := by
  -- Every vertex other than zero occurs in one of the two endpoint lists.
  let ends := 0 :: (es.map Prod.fst ++ es.map Prod.snd)
  have hsub : Finset.range n ⊆ ends.toFinset := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [List.mem_toFinset, List.mem_cons, List.mem_append]
    by_cases h0 : x = 0
    · exact Or.inl h0
    let u : Fin n := ⟨x, hx'⟩
    let z : Fin n := ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := (h u z).nonempty_neighborSet_left (fun e => h0 (congrArg Fin.val e))
    rw [SimpleGraph.mem_neighborSet, edgeGraph, SimpleGraph.fromRel_adj] at hv
    exact Or.inr (hv.2.imp (fun he => List.mem_map_of_mem (f := Prod.fst) he)
      (fun he => List.mem_map_of_mem (f := Prod.snd) he))
  have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le ends)
  simp only [Finset.card_range, ends, List.length_cons, List.length_append, List.length_map] at hc
  have := PolyRaw.length_le_encode_list es
  simp only [PolyRaw.length_encode_prod]
  omega

private abbrev joins (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem joins_iff {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    joins es u.val v.val ↔ (edgeGraph n es).Adj u v := by
  simp only [joins, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem exists_vertex {n : ℕ} {p : ℕ → Prop} :
    (∃ x ∈ List.range n, p x) ↔ ∃ u : Fin n, p u.val := by
  simp only [List.mem_range, Fin.exists_iff, exists_prop]

private theorem forall_vertex {n : ℕ} {p : ℕ → Prop} :
    (∀ x ∈ List.range n, p x) ↔ ∀ u : Fin n, p u.val := by
  simp only [List.mem_range, Fin.forall_iff]

private def asSet (n : ℕ) (L : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u => u.val ∈ L

private def splitCheck (es : List (ℕ × ℕ)) (V C : List ℕ) : Bool :=
  (V.all fun u => decide (u ∉ C) || V.all fun v => decide (v ∉ C ∨ u = v ∨ joins es u v)) &&
    ((V.all fun u => decide (u ∈ C) || V.all fun v => decide (v ∈ C ∨ u = v ∨ ¬joins es u v)) &&
      (V.all fun u => decide (u ∈ C) || V.any fun v => decide (joins es u v)))

private theorem splitCheck_iff {n : ℕ} {es : List (ℕ × ℕ)} {C : List ℕ} :
    splitCheck es (List.range n) C = true ↔
      (edgeGraph n es).IsClique (asSet n C : Set (Fin n)) ∧
      (edgeGraph n es).IsIndepSet ((asSet n C)ᶜ : Finset (Fin n)) ∧
      ∀ u : Fin n, u ∉ asSet n C → ∃ v, (edgeGraph n es).Adj u v := by
  simp only [splitCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, forall_vertex, exists_vertex, joins_iff, Fin.val_inj,
    or_iff_not_imp_left, not_not, SimpleGraph.isClique_iff, SimpleGraph.isIndepSet_iff,
    Set.Pairwise, asSet, Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]

-- The three flags distinguish distances zero, one and two; all false means distance three
-- on a connected split graph when V enumerates the vertices.
private def flags (es : List (ℕ × ℕ)) (V : List ℕ) (u v : ℕ) : Bool × Bool × Bool :=
  (decide (u = v), decide (joins es u v),
    decide (u ≠ v ∧ ¬joins es u v ∧ ∃ z ∈ V, joins es u z ∧ joins es z v))

private def resolvesAll (es : List (ℕ × ℕ)) (V S : List ℕ) : Bool :=
  decide (∀ u ∈ V, ∀ v ∈ V, u = v ∨
    ∃ w ∈ V, w ∈ S ∧ flags es V u w ≠ flags es V w v)

private theorem resolvesAll_iff {n : ℕ} {es : List (ℕ × ℕ)} {S : List ℕ}
    (hc : (edgeGraph n es).Connected) (hd : ∀ x y, (edgeGraph n es).edist x y ≤ 3) :
    resolvesAll es (List.range n) S = true ↔
      ∀ u v : Fin n, u ≠ v → ∃ w ∈ asSet n S,
        (edgeGraph n es).dist u w ≠ (edgeGraph n es).dist w v := by
  rw [resolvesAll, decide_eq_true_eq]
  simp only [forall_vertex, exists_vertex, Fin.val_inj,
    or_iff_not_imp_left, asSet, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    dist_eq_iff_of_edist_le_three hc hd, flags, Prod.mk.injEq, decide_eq_decide, joins_iff]

private def check (q : Input × List ℕ × List ℕ) : Bool :=
  let n := q.1.1
  let es := q.1.2.1
  let K := q.1.2.2
  let V := vertices q.1
  let C := q.2.1
  let S := q.2.2
  decide (n ≤ (bitEncode q.1).length ∧
    (es.dedup = es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
    0 < K ∧ K ≤ n ∧ splitCheck es V C = true ∧ S.length ≤ K ∧ resolvesAll es V S = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.encLen

private theorem polyVertices : PolyRaw vertices := by
  unfold vertices
  refine PolyRaw.range ?_ Polynomial.X fun i => by
    rw [Polynomial.eval_X]
    exact min_le_right _ _
  simp only [Nat.min_def]
  fun_prop

attribute [local fun_prop] polyVertices

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [splitCheck, resolvesAll, flags, joins, ne_eq, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, List.decide_exists_mem, decide_not, Bool.decide_eq_true]
  refine PolyRaw.and_comp (PolyRaw.le (by fun_prop) (PolyRaw.fst.comp PolyRaw.encLen)) ?_
  fun_prop

/-! ### Soundness and completeness -/

private theorem check_sound (i : Input) (b : List ℕ × List ℕ) (h : check (i, b) = true) :
    metricDimensionSplitGraphsDec (bitEncode i) = true := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, S⟩ := b
  simp only [check, decide_eq_true_eq, List.dedup_eq_self] at h
  obtain ⟨hn, he, hk, hkn, hc, hs, hr⟩ := h
  rw [vertices, Nat.min_eq_left hn, splitCheck_iff] at hc
  obtain ⟨hC, hI, hN⟩ := hc
  have hconn := connected_of_split (hk.trans_le hkn) hC hI hN
  rw [vertices, Nat.min_eq_left hn, resolvesAll_iff hconn
    (connected_split_edist_le_three hC hI hN)] at hr
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨he, hconn, hk, hkn⟩, ⟨_, hC, hI⟩⟩, asSet n S, ?_, hr⟩
  refine le_trans ?_ ((List.toFinset_card_le S).trans hs)
  exact Finset.card_le_card_of_injOn Fin.val
    (fun _ hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn

private theorem check_complete (i : Input)
    (h : metricDimensionSplitGraphsDec (bitEncode i) = true) :
    ∃ b, check (i, b) = true ∧ (bitEncode b).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, es, K⟩ := i
  simp only [metricDimensionSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨⟨⟨he, hc, hk, hkn⟩, hsplit⟩, S, hs, hr⟩ := h
  obtain ⟨C, hC, hI, hN⟩ := split_connected_witness hc hsplit
  have hn := vertex_bound (K := K) (n := n) (es := es) hc
  let labels (T : Finset (Fin n)) := T.toList.map Fin.val
  refine ⟨(labels C, labels S), ?_, ?_⟩
  · have hset (T : Finset (Fin n)) : asSet n (labels T) = T := by
      ext u
      simp only [asSet, Finset.mem_filter, Finset.mem_univ, true_and, labels,
        List.mem_map_of_injective Fin.val_injective, Finset.mem_toList]
    simp only [check, decide_eq_true_eq, List.dedup_eq_self]
    simp only [vertices, Nat.min_eq_left hn, splitCheck_iff,
      resolvesAll_iff hc (connected_split_edist_le_three hC hI hN), hset]
    exact ⟨hn, he, hk, hkn, ⟨hC, hI, hN⟩, by simpa [labels] using hs, hr⟩
  · have bound (T : Finset (Fin n)) : (bitEncode (labels T)).length ≤ n * (2 * n + 1) := by
      refine (PolyRaw.length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro x hx
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
        rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans u.isLt.le
      · simpa [labels] using Finset.card_le_univ T
    rw [PolyRaw.length_encode_prod]
    have hC' := bound C
    have hS' := bound S
    nlinarith

/-! ### Membership in NP -/

/-- **METRIC DIMENSION for split graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricDimensionSplitGraphs_mem_NP :
    metricDimensionSplitGraphsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i : Input => metricDimensionSplitGraphsDec (bitEncode i) = true)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    ?_ polyCheck check_sound (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [metricDimensionSplitGraphsDec, hx]
  · intro i hi
    simpa using check_complete i hi

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
