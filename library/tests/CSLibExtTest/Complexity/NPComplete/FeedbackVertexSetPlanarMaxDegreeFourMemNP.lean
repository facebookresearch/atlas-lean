/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFourMemNP

/-! # Tests for FEEDBACK VERTEX SET on planar graphs of maximum degree 4 -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding
open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

/-- A triangle with the bound `k`. -/
private def triangle (k : ℕ) : FeedbackVertexSetInstance := (3, [(0, 1), (1, 2), (2, 0)], k)

/-- The star with the center `0` and five leaves, with the bound `0`. -/
private def star : FeedbackVertexSetInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], 0)

/-! ### The test of a certificate -/

-- Deleting vertex `0` leaves the edge between `1` and `2`, an arc from `1` to its parent `2`.
example : forestTest (triangle 1, [0], [(1, 2, 1)]) = true := by decide
-- The bound on the number of deleted vertices is checked.
example : forestTest (triangle 0, [0], [(1, 2, 1)]) = false := by decide
-- An edge that remains needs an arc.
example : forestTest (triangle 1, [0], []) = false := by decide
-- Arcs around the triangle do not agree: a depth fails to decrease, or a vertex has two parents.
example : forestTest (triangle 1, [], [(0, 1, 2), (1, 2, 1), (2, 0, 0)]) = false := by decide
example : forestTest (triangle 1, [], [(0, 1, 2), (1, 2, 1), (0, 2, 2)]) = false := by decide
-- A loop and a pair with an end outside the graph are not edges and need no arc.
example : forestTest ((2, [(1, 1), (0, 2), (3, 1)], 0), [], []) = true := by decide
-- The number of vertices may be exponential in the length of the encoding.
example : forestTest ((2 ^ 80, [(0, 1)], 0), [], [(1, 0, 1)]) = true := by decide
-- This test says nothing about degrees.
example : forestTest (star, [], [(1, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (5, 0, 1)]) = true :=
  by decide

/-! ### The instance of CHROMATIC NUMBER -/

example : coloringInstance (triangle 1) = (3, [(0, 1), (1, 2), (2, 0)], 3) := rfl
example : coloringInstance (0, [], 5) = (1, [], 1) := rfl

/-! ### The decision problem -/

private theorem dec_iff (i : FeedbackVertexSetInstance) :
    feedbackVertexSetPlanarMaxDegreeFourDec (bitEncode i) = true ↔
      WellFormed i ∧ FeedbackVertexSetFeasible i := by
  simp [feedbackVertexSetPlanarMaxDegreeFourDec]

-- A single edge is accepted with the bound `0`.
example : feedbackVertexSetPlanarMaxDegreeFourDec
    (bitEncode ((2, [(0, 1)], 0) : FeedbackVertexSetInstance)) = true := by
  classical
  refine (dec_iff _).2 ⟨⟨by simp [FeedbackVertexSet.WellFormed], Or.inr ⟨fun v => (v.val, 0),
    fun v w h => Fin.ext (by simpa using h), fun v w h => by simpa [Fin.val_inj] using h.ne,
    fun v w x y h₁ h₂ h => ?_⟩, fun v => (SimpleGraph.degree_lt_card_verts v).le.trans (by simp)⟩,
    forestTest_sound (c := ([], [(1, 0, 1)])) (by decide)⟩
  have := h₁.ne
  have := h₂.ne
  exact absurd (Set.pair_eq_pair_iff.2 (by omega)) h

-- The graph without vertices is accepted, with every bound.
example (k : ℕ) : feedbackVertexSetPlanarMaxDegreeFourDec
    (bitEncode ((0, [], k) : FeedbackVertexSetInstance)) = true :=
  (dec_iff _).2 ⟨⟨by simp [FeedbackVertexSet.WellFormed], Or.inl (by simp), fun v => v.elim0⟩,
    forestTest_sound (c := ([], [])) (by simp [forestTest])⟩

-- The triangle is rejected with the bound `0`.
example : feedbackVertexSetPlanarMaxDegreeFourDec (bitEncode (triangle 0)) = false := by
  have edge : ∀ a b : Fin 3, a ≠ b → (a.val, b.val) ∈ [(0, 1), (1, 2), (2, 0)] ∨
      (b.val, a.val) ∈ [(0, 1), (1, 2), (2, 0)] := by decide
  rw [Bool.eq_false_iff, ne_eq, dec_iff]
  rintro ⟨-, S, hS, hf⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
  obtain ⟨d, -, hne, hu⟩ := FeedbackVertexSetBipartite.forest_depth hf
  let v (a : Fin 3) : ↥(↑(∅ᶜ : Finset (Fin 3)) : Set (Fin 3)) := ⟨a, by simp⟩
  have ne (a b : Fin 3) (h : a ≠ b) : d (v a) ≠ d (v b) := hne _ _ ⟨h, edge a b h⟩
  have two (a b c : Fin 3) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
      ¬ (d (v b) < d (v a) ∧ d (v c) < d (v a)) := fun hd =>
    h.2.2 (congrArg Subtype.val (hu (v a) (v b) (v c) ⟨h.1, edge a b h.1⟩
      ⟨h.2.1, edge a c h.2.1⟩ hd.1 hd.2))
  have := ne 0 1 (by decide)
  have := ne 1 2 (by decide)
  have := ne 2 0 (by decide)
  have := two 0 1 2 (by decide)
  have := two 1 2 0 (by decide)
  have := two 2 0 1 (by decide)
  omega

-- The star is a planar forest, but its center has degree 5.
example : feedbackVertexSetPlanarMaxDegreeFourDec (bitEncode star) = false := by
  have edge : ∀ v : Fin 6, v ≠ 0 → (0, v.val) ∈ star.2.1 := by decide
  classical
  rw [Bool.eq_false_iff, ne_eq, dec_iff]
  rintro ⟨⟨-, -, h⟩, -⟩
  have : (Finset.univ.erase (0 : Fin 6)).card ≤ (Graph star).degree (0 : Fin 6) :=
    Finset.card_le_card fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).2
      ⟨(Finset.ne_of_mem_erase hv).symm, Or.inl (edge v (Finset.ne_of_mem_erase hv))⟩
  have := this.trans (h (0 : Fin 6))
  simp at this

-- An edge listed in both directions makes the instance malformed.
example : feedbackVertexSetPlanarMaxDegreeFourDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : FeedbackVertexSetInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_iff]
  rintro ⟨⟨h, -⟩, -⟩
  exact (h.2 (0, 1) (by simp)).2.2.2 (by simp)

-- A bitstring that does not decode is rejected.
example : feedbackVertexSetPlanarMaxDegreeFourDec [true] = false := rfl

example : feedbackVertexSetPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetPlanarMaxDegreeFour_mem_NP

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour
