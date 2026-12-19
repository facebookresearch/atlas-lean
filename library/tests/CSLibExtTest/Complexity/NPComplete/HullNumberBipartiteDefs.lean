/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

open SimpleGraph
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HullNumberBipartiteInstance) :
    hullNumberBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧ HullNumberBipartiteFeasible i := by
  simp [hullNumberBipartiteDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, with bound `2`. -/
private abbrev edge : HullNumberBipartiteInstance := (2, [(0, 1)], 2)

/-- Two vertices and no edge, with bound `1`. -/
private abbrev empty2 : HullNumberBipartiteInstance := (2, [], 1)

/-- The triangle, with bound `3`. -/
private abbrev triangle : HullNumberBipartiteInstance := (3, [(0, 1), (1, 2), (2, 0)], 3)

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- The single edge is well formed. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by decide, isBipartite_of_parity ?_, by decide⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Two vertices and no edge are well formed. -/
private theorem empty2_wellFormed : WellFormed empty2 :=
  ⟨by decide, isBipartite_of_parity fun u v h => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h, by decide⟩

/-- Every vertex set is a hull set when it contains all vertices. -/
private theorem univ_hull (i : HullNumberBipartiteInstance) (h : i.1 ≤ i.2.2) :
    HullNumberBipartiteFeasible i :=
  ⟨Finset.univ, by simpa using h, fun C hC _ => Set.eq_univ_of_univ_subset (by simpa using hC)⟩

/-- Without edges, a set of at most one vertex is geodetically convex: the only walk from a
vertex to itself is the trivial one. So no single vertex generates both vertices, and the hull
number is two. -/
private theorem empty2_not_feasible : ¬ HullNumberBipartiteFeasible empty2 := by
  rintro ⟨S, hS, h⟩
  have hconv : IsGeodeticallyConvex (Graph empty2) (S : Set (Fin 2)) := by
    intro u hu v hv p _ w hw
    obtain rfl : u = v := Finset.card_le_one.1 hS u hu v hv
    cases p with
    | nil =>
      obtain rfl : w = u := by simpa using hw
      exact hu
    | cons ha _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at ha
  have huniv := h _ le_rfl hconv
  have : S = Finset.univ := by exact_mod_cast huniv
  rw [this] at hS
  simp at hS

/-- The triangle is not bipartite: two colors cannot separate three pairwise adjacent
vertices. -/
private theorem triangle_not_bipartite : ¬ (Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- The decision problem accepts the encoding of the single edge. -/
example : hullNumberBipartiteDec (bitEncode edge) = true := by
  simp [hullNumberBipartiteDec, bitDecode_bitEncode, edge_wellFormed, univ_hull edge le_rfl]

/-- It rejects the encoding of two vertices and no edge, a well-formed instance of hull number
two with bound one. -/
example : WellFormed empty2 ∧ hullNumberBipartiteDec (bitEncode empty2) = false :=
  ⟨empty2_wellFormed, by simp [hullNumberBipartiteDec, bitDecode_bitEncode, empty2_not_feasible]⟩

/-- It rejects the triangle, whose vertex set is a hull set within the bound but which is not
bipartite: only well formedness rejects it. -/
example : HullNumberBipartiteFeasible triangle ∧
    hullNumberBipartiteDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := fun h => triangle_not_bipartite h.2.1
  exact ⟨univ_hull triangle le_rfl, by simp [hullNumberBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `K = 0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : HullNumberBipartiteInstance) := fun h =>
  absurd h.2.2 (by decide)

/-- Malformed: an edge listed twice. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : HullNumberBipartiteInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hullNumberBipartiteDec [true] = false := by
  have h : bitDecode (α := HullNumberBipartiteInstance) [true] = none := rfl
  simp [hullNumberBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite
