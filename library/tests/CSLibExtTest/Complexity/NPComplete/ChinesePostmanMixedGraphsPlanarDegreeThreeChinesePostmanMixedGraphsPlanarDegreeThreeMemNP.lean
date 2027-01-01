/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeChinesePostmanMixedGraphsPlanarDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Preimage
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-!
# CHINESE POSTMAN FOR MIXED GRAPHS, planar, maximum degree 3, equal lengths: tests of membership

The theorem as stated and a corollary for polynomial-time preimages. Then the verifier that the
theorem provides, on a mixed `K₄`, whose vertices all have degree `3`: it accepts a short
certificate for the bound `8`, and rejects every short certificate when the bound is too small, when
the lengths differ, when a vertex has degree `4`, and when the string encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeChinesePostmanMixedGraphsPlanarDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
  (ChinesePostmanMixedGraphsInstance ChinesePostmanMixedGraphsFeasible Step stepLength)
open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree
open MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour (k4Graph k4Graph_isPlanar)

-- The theorem, in the form stated for the problem.
example : chinesePostmanMixedGraphsPlanarDegreeThreeDec ∈ Cslib.Complexity.NP :=
  chinesePostmanMixedGraphsPlanarDegreeThree_mem_NP

-- Every problem with a polynomial-time many-one reduction to the restricted problem is in NP.
example {L : Cslib.Complexity.DecisionProblem}
    (h : Cslib.Complexity.PolyManyOneRed L chinesePostmanMixedGraphsPlanarDegreeThreeDec) :
    L ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed
    chinesePostmanMixedGraphsPlanarDegreeThree_mem_NP h

/-- The directed triangle `0 → 1 → 2 → 0` and undirected edges from its vertices to `3`, the last
one of length `l` and all others of length `1`; bound `B`. -/
private abbrev wheel (l B : ℕ) : ChinesePostmanMixedGraphsInstance :=
  (4, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], [(0, 3, 1), (1, 3, 1), (2, 3, l)], B)

private theorem wheel_graph (l B : ℕ) : underlyingGraph (wheel l B) = k4Graph := by
  change underlyingGraph (wheel 0 0) = k4Graph
  ext u v
  simp only [underlyingGraph, k4Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  revert u v
  decide

private theorem wheel_wellFormed {B : ℕ} (hB : B = 8 ∨ B = 5) : WellFormed (wheel 1 B) := by
  rcases hB with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨1, by decide⟩,
      wheel_graph 1 _ ▸ k4Graph_isPlanar, fun v => ?_⟩
    by_cases hv : v < 4
    · exact (by decide : ∀ v < 4, mixedDegree (wheel 1 0) v ≤ 3) v hv
    · refine (Nat.le_of_eq (List.countP_eq_zero.2 fun e he h => hv ?_)).trans (Nat.zero_le 3)
      have hlt : ∀ e ∈ (wheel 1 0).2.1 ++ (wheel 1 0).2.2.1, e.1 < 4 ∧ e.2.1 < 4 := by decide
      rcases of_decide_eq_true h with rfl | rfl
      exacts [(hlt e he).1, (hlt e he).2]

-- The degree bound is attained at every vertex.
example : ∀ v < 4, mixedDegree (wheel 1 8) v = 3 := by decide

/-- Around the triangle, `0 - 3 - 1`, again `1 → 2`, and `2 - 3 - 0`: length `8`. -/
private theorem wheel_feasible : ChinesePostmanMixedGraphsFeasible (wheel 1 8) :=
  ⟨[(true, 0, true), (true, 1, true), (true, 2, true), (false, 0, true), (false, 1, false),
    (true, 1, true), (false, 2, true), (false, 0, false)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- A walk through the six edges of the mixed `K₄` has length at least `6`. -/
private theorem wheel_infeasible : ¬ChinesePostmanMixedGraphsFeasible (wheel 1 5) := by
  rintro ⟨walk, hidx, -, -, hA, hE, hsum⟩
  have hlen : ∀ s ∈ walk, stepLength (wheel 1 5) s = 1 := by
    rintro ⟨b, j, o⟩ hs
    have hj : j < 3 := by simpa using hidx _ hs
    exact (by decide : ∀ b o, ∀ j < 3, stepLength (wheel 1 5) (b, j, o) = 1) b o j hj
  have hs : (walk.map (stepLength (wheel 1 5))).sum = walk.length := by
    rw [List.map_congr_left hlen]
    simp
  have hsub : (Finset.univ ×ˢ Finset.range 3 : Finset (Bool × ℕ)) ⊆
      (walk.map fun s => (s.1, s.2.1)).toFinset := by
    rintro ⟨b, j⟩ h
    have hj : j < 3 := by simpa using h
    clear h
    rw [List.mem_toFinset, List.mem_map]
    cases b
    · obtain ⟨s, hs, h₁, h₂⟩ := hE j hj
      exact ⟨s, hs, Prod.ext h₁ h₂⟩
    · obtain ⟨s, hs, h₁, h₂⟩ := hA j hj
      exact ⟨s, hs, Prod.ext h₁ h₂⟩
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [List.length_map, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Finset.card_range] at hcard
  have : walk.length ≤ 5 := hs ▸ hsum
  omega

/-- Four undirected edges at the vertex `0`, which a closed walk of length `8` covers. -/
private abbrev star : ChinesePostmanMixedGraphsInstance :=
  (5, [], [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1)], 8)

private theorem star_feasible : ChinesePostmanMixedGraphsFeasible star :=
  ⟨[(false, 0, true), (false, 0, false), (false, 1, true), (false, 1, false), (false, 2, true),
    (false, 2, false), (false, 3, true), (false, 3, false)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

-- With length `2` for the last edge, the walk above has length `9`, which the bound allows.
private theorem unequal_feasible : ChinesePostmanMixedGraphsFeasible (wheel 2 9) :=
  ⟨[(true, 0, true), (true, 1, true), (true, 2, true), (false, 0, true), (false, 1, false),
    (true, 1, true), (false, 2, true), (false, 0, false)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem dec_iff (i : ChinesePostmanMixedGraphsInstance) :
    chinesePostmanMixedGraphsPlanarDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i := by
  simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, bitDecode_bitEncode]

-- The theorem provides a polynomial-time verifier. It accepts a short certificate for the mixed
-- `K₄` with bound `8`, and no short certificate for the bound `5`, for two different lengths, for
-- a vertex of degree `4`, or for a string that encodes no instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (wheel 1 8)).length ∧
        R (bitEncode (wheel 1 8), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (wheel 1 5)).length →
        R (bitEncode (wheel 1 5), w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (wheel 2 9)).length →
        R (bitEncode (wheel 2 9), w) = false) ∧
      (∀ w, w.length ≤ p.eval (bitEncode star).length → R (bitEncode star, w) = false) ∧
      ∀ w, w.length ≤ p.eval [true].length → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := chinesePostmanMixedGraphsPlanarDegreeThree_mem_NP
  have no {x : List Bool} (hx : ¬chinesePostmanMixedGraphsPlanarDegreeThreeDec x = true)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false :=
    Bool.eq_false_iff.2 fun hv => hx ((h x).2 ⟨w, hw, hv⟩)
  refine ⟨p, R, hR, (h _).1 ((dec_iff _).2 ⟨wheel_wellFormed (.inl rfl), wheel_feasible⟩),
    no fun hx => wheel_infeasible ((dec_iff _).1 hx).2, no fun hx => ?_, no fun hx => ?_,
    no fun hx => ?_⟩
  · obtain ⟨c, hc⟩ := ((dec_iff _).1 hx).1.2.1
    have h₁ : 1 = c := hc (0, 1, 1) (by decide)
    have h₂ : 2 = c := hc (2, 3, 2) (by decide)
    omega
  · exact absurd (((dec_iff _).1 hx).1.2.2.2 0) (by decide)
  · have hd : bitDecode (α := ChinesePostmanMixedGraphsInstance) [true] = none := rfl
    simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, hd] at hx

-- Each of the first three rejections has a single cause: the first instance is well formed, and the
-- other two have covering walks within their bounds.
example : WellFormed (wheel 1 5) ∧ ChinesePostmanMixedGraphsFeasible (wheel 2 9) ∧
    ChinesePostmanMixedGraphsFeasible star :=
  ⟨wheel_wellFormed (.inr rfl), unequal_feasible, star_feasible⟩

end CSLibExtTest.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeChinesePostmanMixedGraphsPlanarDegreeThreeMemNP
