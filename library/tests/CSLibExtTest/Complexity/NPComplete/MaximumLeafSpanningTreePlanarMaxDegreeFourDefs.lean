/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumLeafSpanningTreeInstance) :
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, bitDecode_bitEncode]

/-- The degree of a vertex of an edge-list graph counts the other vertices it is listed with. -/
private theorem degree_edgeGraph (n : ℕ) (es : List (ℕ × ℕ)) (v : Fin n)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v)] :
    (Cslib.Complexity.Karp.edgeGraph n es).degree v = (Finset.univ.filter fun w : Fin n =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- Every graph on two vertices is drawn without crossings on a line. -/
private theorem isPlanar_two (G : SimpleGraph (Fin 2)) : G.IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact Fin.ext h
  · intro v w hvw h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact G.ne_of_adj hvw (Fin.ext h)
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    have h1 := G.ne_of_adj hvw
    have h2 := G.ne_of_adj hxy
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := v.isLt; have := w.isLt; have := x.isLt; have := y.isLt
    ext z
    have := z.isLt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega

/-- The edge `0 - 1` is a spanning tree of itself in which both ends are leaves. -/
private theorem edge_feasible (es : List (ℕ × ℕ)) (h : [(0, 1)].Sublist es) (K : ℕ)
    (hK : K ≤ 2) : MaximumLeafSpanningTreeFeasible (2, es, K) := by
  have hadj : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj 0 1 := by
    simp [Cslib.Complexity.Karp.edgeGraph]
  refine ⟨[(0, 1)], h, by simp, rfl, ⟨fun u v => ?_⟩, Finset.univ, by simpa, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · rfl
  · intro v _
    fin_cases v
    · exact ⟨(0, 1), ⟨by simp, Or.inl rfl⟩, fun e he => List.mem_singleton.mp he.1⟩
    · exact ⟨(0, 1), ⟨by simp, Or.inr rfl⟩, fun e he => List.mem_singleton.mp he.1⟩

open Classical in
/-- A graph on two vertices has maximum degree at most four. -/
private theorem degree_two (es : List (ℕ × ℕ)) (v : Fin 2) :
    (Cslib.Complexity.Karp.edgeGraph 2 es).degree v ≤ 4 := by
  rw [degree_edgeGraph]
  exact (Finset.card_le_univ _).trans (by simp)

/-- The single edge `0 - 1`, asking for two leaves. -/
private abbrev yes : MaximumLeafSpanningTreeInstance := (2, [(0, 1)], 2)

/-- The single edge is a well-formed planar instance of maximum degree one. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨by unfold MaximumLeafSpanningTree.WellFormed; decide, isPlanar_two _, degree_two _, by decide,
    by decide⟩

/-- The single edge is accepted with both of its ends as leaves. -/
example : maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode yes) = true := by
  simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, bitDecode_bitEncode, yes_wellFormed,
    edge_feasible [(0, 1)] (List.Sublist.refl _) 2 le_rfl]

/-- Two vertices and no edge, asking for one leaf. -/
private abbrev noEdge : MaximumLeafSpanningTreeInstance := (2, [], 1)

/-- The edgeless instance on two vertices is well formed. -/
private theorem noEdge_wellFormed : WellFormed noEdge :=
  ⟨by unfold MaximumLeafSpanningTree.WellFormed; decide, isPlanar_two _, degree_two _, by decide,
    by decide⟩

/-- Without edges there is no spanning tree on two vertices: it would need one edge. -/
private theorem noEdge_not_feasible : ¬ MaximumLeafSpanningTreeFeasible noEdge := by
  rintro ⟨T, hs, -, hlen, -⟩
  rw [List.sublist_nil.mp hs] at hlen
  simp at hlen

/-- The edgeless instance is rejected although it is well formed. -/
example : maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode noEdge) = false := by
  simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, bitDecode_bitEncode, noEdge_not_feasible]

/-- The star with centre `0` and five leaves. -/
private abbrev star : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]

/-- The star with five leaves is connected. -/
private theorem star_connected : (Cslib.Complexity.Karp.edgeGraph 6 star).Connected := by
  have r0 : ∀ w : Fin 6, (Cslib.Complexity.Karp.edgeGraph 6 star).Reachable 0 w := by
    intro w
    fin_cases w
    · rfl
    all_goals exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
  exact ⟨fun u v => (r0 u).symm.trans (r0 v)⟩

/-- The star is a spanning tree of itself with its five leaves. -/
private theorem star_feasible : MaximumLeafSpanningTreeFeasible (6, star, 5) := by
  refine ⟨star, List.Sublist.refl _, by decide, rfl, star_connected, {1, 2, 3, 4, 5}, by decide,
    fun v hv => ?_⟩
  have hv0 : (v : ℕ) ≠ 0 := by fin_cases v <;> simp_all
  refine ⟨(0, v), ⟨?_, Or.inr rfl⟩, ?_⟩
  · fin_cases v <;> simp_all
  · rintro e ⟨he, hev⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, true_and] at hev ⊢ <;> omega

open Classical in
/-- The centre of the star has degree five, so the instance is malformed. -/
private theorem star_not_wellFormed : ¬ WellFormed (6, star, 5) := by
  rintro ⟨-, -, hdeg, -⟩
  have h := hdeg 0
  rw [degree_edgeGraph] at h
  revert h
  decide

/-- The degree bound matters: the feasible star is rejected. -/
example : MaximumLeafSpanningTreeFeasible (6, star, 5) ∧
    maximumLeafSpanningTreePlanarMaxDegreeFourDec (bitEncode (6, star, 5)) = false :=
  ⟨star_feasible, by
    simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, bitDecode_bitEncode, star_not_wellFormed]⟩

/-- Malformed: the bound on the leaves is zero, although the single edge is feasible. -/
example : MaximumLeafSpanningTreeFeasible (2, [(0, 1)], 0) ∧ ¬ WellFormed (2, [(0, 1)], 0) :=
  ⟨edge_feasible _ (List.Sublist.refl _) 0 (by decide), by
    rintro ⟨-, -, -, h, -⟩
    exact absurd h (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLeafSpanningTreePlanarMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := MaximumLeafSpanningTreeInstance) [true] = none := rfl
  simp [maximumLeafSpanningTreePlanarMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour
