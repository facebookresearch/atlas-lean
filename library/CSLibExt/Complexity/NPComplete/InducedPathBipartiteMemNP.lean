/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedPathBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INDUCED PATH for bipartite graphs belongs to NP

The certificate pairs a list of the endpoints of edges that lie in one color class with the list of
the vertices of an induced path, in order. The verifier checks that the instance is well formed,
that every edge has exactly one endpoint in the first list, and that the second list has at least
`K` entries, all of them vertices. It compares every two entries at different positions: the
vertices must differ, and must be adjacent exactly when the positions are consecutive.

The vertex count is binary. The verifier never enumerates all vertices: apart from the first
vertex, every vertex on a path occurs in the edge list. This bounds the length of the second list
even in the presence of many isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open MetaMathlibExt BitstringEncoding
open InducedPath (InducedPathInstance InducedPathFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × List ℕ

-- The condition on the vertices `u` and `v` at the positions `a` and `b` of the path.
private def PathPair (E : Pairs) (a b u v : ℕ) : Prop :=
  a = b ∨ u ≠ v ∧ (((u, v) ∈ E ∨ (v, u) ∈ E) ↔ (a + 1 = b ∨ b + 1 = a))

private def Check (i : InducedPathInstance) (c : Certificate) : Prop :=
  InducedPath.WellFormed i ∧ (∀ e ∈ i.2.1, e.1 ∈ c.1 ↔ e.2 ∉ c.1) ∧
    i.2.2 ≤ c.2.length ∧ (∀ v ∈ c.2, v < i.1) ∧
    ∀ a ∈ List.range c.2.length, ∀ b ∈ List.range c.2.length,
      PathPair i.2.1 a b (c.2.getD a 0) (c.2.getD b 0)

private instance instDecidableCheck (i : InducedPathInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check InducedPath.WellFormed PathPair
  infer_instance

private theorem pathPair_iff {n m : ℕ} {E : Pairs} {a b : Fin m} {u v : Fin n} :
    PathPair E a b u v ↔
      a = b ∨ u ≠ v ∧ ((edgeGraph n E).Adj u v ↔ (SimpleGraph.pathGraph m).Adj a b) := by
  simp only [PathPair, edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj, ne_eq,
    Fin.ext_iff]
  tauto

private theorem sound {i : InducedPathInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ InducedPathFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, R⟩ := c
  obtain ⟨hw, hC, hK, hR, hp⟩ := h
  let f (a : Fin R.length) : Fin n := ⟨R[a], hR _ (List.getElem_mem _)⟩
  have hf (a b : Fin R.length) := (pathPair_iff (n := n) (u := f a) (v := f b)).mp (by
    simpa [f] using hp a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt))
  have hi : Function.Injective f := fun a b he => (hf a b).elim id fun h => absurd he h.1
  refine ⟨⟨hw, ?_⟩, R.length, hK, ⟨⟨⟨f, hi⟩, fun {a b} => ?_⟩⟩⟩
  · exact (SimpleGraph.Coloring.mk (fun v : Fin n => decide (v.val ∈ C)) fun {u v} h => by
      have := h.2.imp (hC _) (hC _)
      grind).colorable
  · rcases hf a b with rfl | h
    · simp
    · exact h.2

-- Each position except the last has an edge to its successor, so its image is an endpoint.
private theorem path_order_le {n m : ℕ} {E : Pairs}
    (f : SimpleGraph.Embedding (SimpleGraph.pathGraph m) (edgeGraph n E)) :
    m ≤ 2 * E.length + 1 := by
  let g (a : Fin (m - 1)) : Fin m := ⟨a.val, by omega⟩
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let p (a : Fin (m - 1)) := (f (g a)).val
  have hi : Function.Injective p := fun a b h =>
    Fin.ext (congrArg (@Fin.val m) (f.injective (Fin.ext h)))
  have hs : Finset.univ.image p ⊆ ends.toFinset := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    let b : Fin m := ⟨a.val + 1, by omega⟩
    have ha := f.map_rel_iff.mpr (show (SimpleGraph.pathGraph m).Adj (g a) b from
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    rw [List.mem_toFinset, List.mem_append]
    rcases ha.2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  have h := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  simp only [ends, List.length_append, List.length_map] at h
  omega

private theorem complete {i : InducedPathInstance} (hw : WellFormed i)
    (hf : InducedPathFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 3 * (bitEncode i).length ^ 2 + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, ⟨col⟩⟩ := hw
  obtain ⟨m, hK, ⟨f⟩⟩ := hf
  let C := (E.map Prod.fst ++ E.map Prod.snd).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 0
  let R := List.ofFn fun a => (f a).val
  have hR : R.length = m := List.length_ofFn
  have hRn : ∀ v ∈ R, v < n := fun v hv => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
    exact (f a).isLt
  refine ⟨(C, R), ⟨hw, fun e he => ?_, hK.trans hR.ge, hRn, fun a ha b hb => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    have hne := col.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩) ⟨by simpa using h₃, .inl he⟩
    have m₁ : e.1 ∈ C ↔ col ⟨e.1, h₁⟩ = 0 := by grind
    have m₂ : e.2 ∈ C ↔ col ⟨e.2, h₂⟩ = 0 := by grind
    rw [m₁, m₂]
    omega
  · rw [List.mem_range, hR] at ha hb
    have h := pathPair_iff (E := E) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (u := f ⟨a, ha⟩) (v := f ⟨b, hb⟩)
    simpa [R, ha, hb] using h.mpr (or_iff_not_imp_left.mpr fun hab =>
      ⟨fun h => hab (f.injective h), f.map_rel_iff⟩)
  · have hE := PolyRaw.length_le_encode_list E
    have hm := path_order_le f
    have hCl : C.length ≤ 2 * E.length := (List.length_filter_le _ _).trans (by simp; omega)
    have size (l : List ℕ) (hl : ∀ v ∈ l, v < n) := list_nat_encode_length_le l n.size fun v hv =>
      Nat.size_le_size (hl v hv).le
    have hC := size C fun v hv => (of_decide_eq_true (List.mem_filter.mp hv).2).fst
    have hR' := size R hRn
    have h : (2 * C.length + R.length) * (2 * n.size + 1) ≤
        3 * (2 * (bitEncode E).length + 1 + K.size) * (2 * n.size + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only at hm; omega)
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : InducedPathInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, InducedPath.WellFormed, PathPair, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide,
    List.decide_forall_mem]
  fun_prop

/-- **INDUCED PATH for bipartite graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem inducedPathBipartite_mem_NP :
    inducedPathBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := InducedPathInstance) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ InducedPathFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (3 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases h : bitDecode (α := InducedPathInstance) x <;> simp [inducedPathBipartiteDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
