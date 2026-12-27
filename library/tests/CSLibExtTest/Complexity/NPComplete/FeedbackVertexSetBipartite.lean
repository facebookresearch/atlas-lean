/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

/-!
# Tests for bipartite FEEDBACK VERTEX SET
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetBipartite

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

private def square (k : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], k)

private def colors : List (ℕ × ℕ) := [(0, 1), (1, 0), (0, 1), (1, 0)]

-- Removing vertex zero leaves a path rooted at vertex two.
private def cut : Certificate := (colors, [0], [(1, 2, 1), (3, 2, 1)])

example : feedbackVertexSetBipartiteDec (bitEncode (square 1)) = true := by
  classical
  simp only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (c := cut) (by decide)

example : verify (bitEncode (square 1), bitEncode cut) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The same certificate exceeds a zero budget.
example : check (square 0) cut = false := by decide

-- Orienting the entire cycle either fails the depth test or gives a child two parents.
example : check (square 0) (colors, [], [(0, 1, 3), (1, 2, 2), (2, 3, 1), (3, 0, 0)]) =
    false := by decide

example : check (square 0) (colors, [], [(0, 1, 2), (1, 2, 1), (3, 2, 1), (0, 3, 2)]) =
    false := by decide

-- A deleted vertex does not excuse a coloring conflict in the original graph.
example : check (3, [(0, 1), (1, 2), (2, 0)], 1)
    ([(0, 1), (1, 0), (0, 0)], [0], [(1, 2, 1)]) = false := by decide

example : check (0, [], 0) ([], [], []) = true := by decide

example : check (2 ^ 80, [(0, 1)], 0) ([(0, 1)], [], [(1, 0, 1)]) = true := by decide

example : feedbackVertexSetBipartiteDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetBipartiteDec, h]

example : verify (bitEncode (square 1), [true]) = false := by decide

-- Even a witness outside the polynomial length bound cannot make malformed input pass.
example : ∃ V : List Bool × List Bool → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ w, V ([true], w) = false := by
  obtain ⟨V, hp, -, hs⟩ := exists_verifier
  refine ⟨V, hp, fun w => Bool.eq_false_iff.mpr fun h => ?_⟩
  have bad : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  have := hs [true] w h
  simp [feedbackVertexSetBipartiteDec, bad] at this

-- The forest API tolerates records that do not describe an edge of this graph.
example : ∃ d : Fin 1 → ℕ, ∀ v, d v = 0 := by
  have hf : (⊥ : SimpleGraph (Fin 1)).IsAcyclic :=
    forest_of_arcs Fin.val Fin.val_injective [(1, 0, 1)] (by simp) (by decide)
  obtain ⟨d, hd, -⟩ := forest_depth hf
  exact ⟨d, fun v => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by simpa using hd v))⟩

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetBipartite
