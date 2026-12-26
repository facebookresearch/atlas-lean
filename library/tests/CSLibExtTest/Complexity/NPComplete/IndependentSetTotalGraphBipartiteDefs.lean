/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentSetTotalGraphBipartiteInstance) :
    independentSetTotalGraphBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentSetTotalGraphBipartiteFeasible i := by
  simp [independentSetTotalGraphBipartiteDec, bitDecode_bitEncode]

/-- The total graph of `H`, as in the well-formedness condition: `H`, its line graph, and each
vertex joined to the edges that contain it. -/
private abbrev totalGraph {m : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph (Fin m ⊕ H.edgeSet) :=
  (H ⊕g H.lineGraph) ⊔ SimpleGraph.fromRel fun x y =>
    ∃ (a : Fin m) (e : H.edgeSet), x = Sum.inl a ∧ y = Sum.inr e ∧ a ∈ (e : Sym2 (Fin m))

/-- One vertex is the total graph of the one-vertex graph, which has no edge. -/
private def oneIso : Graph ((1, [], 1) : IndependentSetTotalGraphBipartiteInstance) ≃g
    totalGraph (⊥ : SimpleGraph (Fin 1)) where
  toFun _ := .inl 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv x := by
    cases x with
    | inl a => rw [Subsingleton.elim a 0]
    | inr e => exact absurd e.2 (by simp)
  map_rel_iff' {a b} := by
    rw [Subsingleton.elim a b]
    simp

/-- The only edge of the complete graph on two vertices. -/
private def e01 : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩

/-- The complete graph on two vertices has only the edge `0 - 1`. -/
private theorem edge_eq (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) : e = e01 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk a b =>
    apply Subtype.ext
    simp only [e01]
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- The vertices of the total graph of a single edge: its two ends, then the edge. -/
private def triTo : Fin 3 → Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inr e01

/-- The inverse numbering. -/
private def triFrom : Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet → Fin 3
  | .inl a => a.castSucc
  | .inr _ => 2

/-- The triangle on `0, 1, 2`, with bound `2`. -/
private abbrev triangle : IndependentSetTotalGraphBipartiteInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], 2)

/-- The triangle is the total graph of a single edge. -/
private def triangleIso : Graph triangle ≃g
      totalGraph (⊤ : SimpleGraph (Fin 2)) where
  toFun := triTo
  invFun := triFrom
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    cases x with
    | inl a => fin_cases a <;> rfl
    | inr e => rw [edge_eq e]; rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> simp [triTo, e01, Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The one-vertex graph and the complete graph on two vertices are bipartite. -/
private theorem bot_bipartite : (⊥ : SimpleGraph (Fin 1)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => absurd h (by simp)⟩

/-- The complete graph on two vertices is bipartite: color each vertex by itself. -/
private theorem top_bipartite : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk id fun h => by simpa using h⟩

/-- The decision problem accepts one vertex with bound `1`. -/
example : independentSetTotalGraphBipartiteDec
    (bitEncode ((1, [], 1) : IndependentSetTotalGraphBipartiteInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, ⟨1, ⊥, bot_bipartite, ⟨oneIso⟩⟩, by decide, by decide⟩,
    ⟨Finset.univ, by simp, fun a _ b _ h => absurd (Subsingleton.elim a b) h⟩⟩

/-- It rejects the triangle with bound `2`: it is the total graph of a single edge, and any two
of its vertices are adjacent. -/
example :
    WellFormed triangle ∧ independentSetTotalGraphBipartiteDec (bitEncode triangle) = false := by
  have hinf : ¬ IndependentSetTotalGraphBipartiteFeasible triangle := by
    rintro ⟨s, hs, hind⟩
    have h1 : 1 < s.card := by change 2 ≤ s.card at hs; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
    have := hind ha hb hab
    fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact ⟨⟨by decide, ⟨2, ⊤, top_bipartite, ⟨triangleIso⟩⟩, by decide, by decide⟩, by
    simp [independentSetTotalGraphBipartiteDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects a malformed feasible instance: with bound `0` the empty set is independent, and
only the requirement `0 < K` rejects it. -/
example :
    IndependentSetTotalGraphBipartiteFeasible
        ((1, [], 0) : IndependentSetTotalGraphBipartiteInstance) ∧
      independentSetTotalGraphBipartiteDec
        (bitEncode ((1, [], 0) : IndependentSetTotalGraphBipartiteInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : IndependentSetTotalGraphBipartiteInstance) := fun h =>
    absurd h.2.2.1 (by decide)
  exact ⟨⟨∅, by simp, by simp⟩, by
    simp [independentSetTotalGraphBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : IndependentSetTotalGraphBipartiteInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentSetTotalGraphBipartiteDec [true] = false := by
  have h : bitDecode (α := IndependentSetTotalGraphBipartiteInstance) [true] = none := rfl
  simp [independentSetTotalGraphBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite
