/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : MonochromaticTriangleInstance) :
    monochromaticCliqueFixedKDec k (bitEncode i) = true ↔
      MonochromaticTriangle.WellFormed i ∧ MonochromaticCliqueFeasible k i := by
  simp [monochromaticCliqueFixedKDec, bitDecode_bitEncode]

/-- A graph on three vertices with a non-adjacent pair has no triangle: a triangle would use all
three vertices. -/
private theorem cliqueFree3_of_not_adj (H : SimpleGraph (Fin 3)) {a b : Fin 3} (hab : a ≠ b)
    (h : ¬ H.Adj a b) : H.CliqueFree 3 := by
  intro s hs
  have hu : s = Finset.univ := Finset.eq_univ_of_card s (by simp [hs.card_eq])
  exact h (hs.isClique (by simp [hu]) (by simp [hu]) hab)

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : MonochromaticTriangleInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The edge `0 - 1` as a subgraph of the triangle. -/
private abbrev one : SimpleGraph (Fin 3) := Cslib.Complexity.Karp.edgeGraph 3 [(0, 1)]

/-- Color the edge `0 - 1` red and the other two blue: neither color has a triangle. -/
private theorem tri_split :
    one ≤ Graph tri ∧ one.CliqueFree 3 ∧ (Graph tri \ one).CliqueFree 3 := by
  refine ⟨fun u v h => ?_, cliqueFree3_of_not_adj _ (a := 1) (b := 2) (by decide) ?_,
    cliqueFree3_of_not_adj _ (a := 0) (b := 1) (by decide) ?_⟩
  · simp only [Graph, one, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
    fin_cases u <;> fin_cases v <;> simp_all
  · simp [one, Cslib.Complexity.Karp.edgeGraph]
  · simp [one, Cslib.Complexity.Karp.edgeGraph]

/-- With `k = 3` the triangle splits into one red edge and a blue path: accepted. -/
example : monochromaticCliqueFixedKDec 3 (bitEncode tri) = true := by
  have hw : MonochromaticTriangle.WellFormed tri := by
    unfold MonochromaticTriangle.WellFormed; decide
  have hf : MonochromaticCliqueFeasible 3 tri := ⟨one, tri_split⟩
  simp [monochromaticCliqueFixedKDec, bitDecode_bitEncode, hw, hf]

/-- With `k = 2` neither color may contain an edge, so the single edge is rejected. -/
example : monochromaticCliqueFixedKDec 2
    (bitEncode ((2, [(0, 1)]) : MonochromaticTriangleInstance)) = false := by
  have h : ¬ MonochromaticCliqueFeasible 2 ((2, [(0, 1)]) : MonochromaticTriangleInstance) := by
    rintro ⟨G₁, -, h1, h2⟩
    rw [SimpleGraph.cliqueFree_two] at h1 h2
    subst h1
    have hadj : (Graph ((2, [(0, 1)]) : MonochromaticTriangleInstance)).Adj 0 1 := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have := congrArg (fun G : SimpleGraph (Fin 2) => G.Adj 0 1) h2
    simp only [sdiff_bot] at this
    exact (this ▸ hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1)
  simp [monochromaticCliqueFixedKDec, bitDecode_bitEncode, h]

/-- With `k = 2` a graph without edges is accepted. -/
example : monochromaticCliqueFixedKDec 2
    (bitEncode ((2, []) : MonochromaticTriangleInstance)) = true := by
  have hw : MonochromaticTriangle.WellFormed ((2, []) : MonochromaticTriangleInstance) := by
    unfold MonochromaticTriangle.WellFormed; decide
  have hbot : Graph ((2, []) : MonochromaticTriangleInstance) = ⊥ := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hf : MonochromaticCliqueFeasible 2 ((2, []) : MonochromaticTriangleInstance) :=
    ⟨⊥, bot_le, SimpleGraph.cliqueFree_two.mpr rfl, by
      rw [hbot, sdiff_bot]; exact SimpleGraph.cliqueFree_two.mpr rfl⟩
  simp [monochromaticCliqueFixedKDec, bitDecode_bitEncode, hw, hf]

/-- With `k = 0` the empty set is a clique of size `0` in each color, so even a graph without
edges is rejected. -/
example : ¬ MonochromaticCliqueFeasible 0 ((1, []) : MonochromaticTriangleInstance) :=
  fun ⟨_, _, h1, _⟩ => h1 ∅ ⟨by simp, by simp⟩

/-- An edge listed in both directions is malformed. -/
example :
    ¬ MonochromaticTriangle.WellFormed ((2, [(0, 1), (1, 0)]) : MonochromaticTriangleInstance) := by
  unfold MonochromaticTriangle.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : monochromaticCliqueFixedKDec k [true] = false := by
  have h : bitDecode (α := MonochromaticTriangleInstance) [true] = none := rfl
  simp [monochromaticCliqueFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK
