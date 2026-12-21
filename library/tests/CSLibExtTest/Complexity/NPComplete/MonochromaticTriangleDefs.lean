/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MonochromaticTriangleDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MonochromaticTriangleInstance) :
    monochromaticTriangleDec (bitEncode i) = true ↔
      WellFormed i ∧ MonochromaticTriangleFeasible i := by
  simp [monochromaticTriangleDec, bitDecode_bitEncode]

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

/-- Three pairwise adjacent vertices form a triangle. -/
private theorem not_cliqueFree_of_tri {G : SimpleGraph (Fin 6)} {a b c : Fin 6} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) : ¬ G.CliqueFree 3 := fun h =>
  h {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- If `d` is joined in color `X` to three vertices `a, b, c`, then either two of them are joined
in color `X`, closing an `X` triangle with `d`, or all three are joined in color `Y`. -/
private theorem three_fan (X Y : SimpleGraph (Fin 6))
    (hXY : ∀ u v, u ≠ v → X.Adj u v ∨ Y.Adj u v) (hX : X.CliqueFree 3) (hY : Y.CliqueFree 3)
    (a b c d : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : X.Adj d a) (hdb : X.Adj d b) (hdc : X.Adj d c) : False := by
  rcases hXY a b hab with h1 | h1
  · exact not_cliqueFree_of_tri hda hdb h1 hX
  rcases hXY a c hac with h2 | h2
  · exact not_cliqueFree_of_tri hda hdc h2 hX
  rcases hXY b c hbc with h3 | h3
  · exact not_cliqueFree_of_tri hdb hdc h3 hX
  · exact not_cliqueFree_of_tri h1 h2 h3 hY

/-- The complete graph on six vertices. -/
private abbrev k6 : MonochromaticTriangleInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)])

/-- Every two distinct vertices of `k6` are adjacent. -/
private theorem k6_adj (u v : Fin 6) (h : u ≠ v) : (Graph k6).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Ramsey's `R(3, 3) = 6`: every red-blue coloring of the edges of `K₆` has a monochromatic
triangle. Of the five edges at `0`, three have the same color; then the fan lemma applies. -/
private theorem k6_not_feasible : ¬ MonochromaticTriangleFeasible k6 := by
  rintro ⟨X, -, hX, hY⟩
  classical
  have hXY : ∀ u v, u ≠ v → X.Adj u v ∨ (Graph k6 \ X).Adj u v := fun u v h => by
    by_cases hx : X.Adj u v
    · exact Or.inl hx
    · exact Or.inr ⟨k6_adj u v h, hx⟩
  have hYX : ∀ u v, u ≠ v → (Graph k6 \ X).Adj u v ∨ X.Adj u v := fun u v h => (hXY u v h).symm
  rcases hXY 0 1 (by decide) with h1 | h1 <;> rcases hXY 0 2 (by decide) with h2 | h2 <;>
    rcases hXY 0 3 (by decide) with h3 | h3 <;> rcases hXY 0 4 (by decide) with h4 | h4 <;>
    rcases hXY 0 5 (by decide) with h5 | h5 <;>
    first
    | exact three_fan _ _ hXY hX hY 1 2 3 0 (by decide) (by decide) (by decide) h1 h2 h3
    | exact three_fan _ _ hXY hX hY 1 2 4 0 (by decide) (by decide) (by decide) h1 h2 h4
    | exact three_fan _ _ hXY hX hY 1 2 5 0 (by decide) (by decide) (by decide) h1 h2 h5
    | exact three_fan _ _ hXY hX hY 1 3 4 0 (by decide) (by decide) (by decide) h1 h3 h4
    | exact three_fan _ _ hXY hX hY 1 3 5 0 (by decide) (by decide) (by decide) h1 h3 h5
    | exact three_fan _ _ hXY hX hY 1 4 5 0 (by decide) (by decide) (by decide) h1 h4 h5
    | exact three_fan _ _ hXY hX hY 2 3 4 0 (by decide) (by decide) (by decide) h2 h3 h4
    | exact three_fan _ _ hXY hX hY 2 3 5 0 (by decide) (by decide) (by decide) h2 h3 h5
    | exact three_fan _ _ hXY hX hY 2 4 5 0 (by decide) (by decide) (by decide) h2 h4 h5
    | exact three_fan _ _ hXY hX hY 3 4 5 0 (by decide) (by decide) (by decide) h3 h4 h5
    | exact three_fan _ _ hYX hY hX 1 2 3 0 (by decide) (by decide) (by decide) h1 h2 h3
    | exact three_fan _ _ hYX hY hX 1 2 4 0 (by decide) (by decide) (by decide) h1 h2 h4
    | exact three_fan _ _ hYX hY hX 1 2 5 0 (by decide) (by decide) (by decide) h1 h2 h5
    | exact three_fan _ _ hYX hY hX 1 3 4 0 (by decide) (by decide) (by decide) h1 h3 h4
    | exact three_fan _ _ hYX hY hX 1 3 5 0 (by decide) (by decide) (by decide) h1 h3 h5
    | exact three_fan _ _ hYX hY hX 1 4 5 0 (by decide) (by decide) (by decide) h1 h4 h5
    | exact three_fan _ _ hYX hY hX 2 3 4 0 (by decide) (by decide) (by decide) h2 h3 h4
    | exact three_fan _ _ hYX hY hX 2 3 5 0 (by decide) (by decide) (by decide) h2 h3 h5
    | exact three_fan _ _ hYX hY hX 2 4 5 0 (by decide) (by decide) (by decide) h2 h4 h5
    | exact three_fan _ _ hYX hY hX 3 4 5 0 (by decide) (by decide) (by decide) h3 h4 h5

/-- The triangle splits into one red edge and a blue path: the decision problem accepts. -/
example : monochromaticTriangleDec (bitEncode tri) = true := by
  have hw : WellFormed tri := by unfold WellFormed; decide
  have hf : MonochromaticTriangleFeasible tri := ⟨one, tri_split⟩
  simp [monochromaticTriangleDec, bitDecode_bitEncode, hw, hf]

/-- `K₆` is well formed, but every 2-coloring of its edges has a monochromatic triangle: the
decision problem rejects it. -/
example : WellFormed k6 ∧ monochromaticTriangleDec (bitEncode k6) = false :=
  ⟨by unfold WellFormed; decide, by simp [monochromaticTriangleDec, bitDecode_bitEncode,
      k6_not_feasible]⟩

/-- An edge listed in both directions is malformed, although its graph is a single edge, which
has no triangle at all. -/
example : MonochromaticTriangleFeasible ((2, [(0, 1), (1, 0)]) : MonochromaticTriangleInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : MonochromaticTriangleInstance) := by
  refine ⟨⟨⊥, bot_le, SimpleGraph.cliqueFree_of_card_lt (by simp), ?_⟩,
      by unfold WellFormed; decide⟩
  exact SimpleGraph.cliqueFree_of_card_lt (by simp)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : monochromaticTriangleDec [true] = false := by
  have h : bitDecode (α := MonochromaticTriangleInstance) [true] = none := rfl
  simp [monochromaticTriangleDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle
