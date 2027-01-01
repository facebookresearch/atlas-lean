/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityHardness

/-! # Tests for the SAT reduction to Steiner trees in comparability graphs -/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeComparabilityHardness

open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec steinerTreeComparabilityDec :=
  satDec_polyManyOneRed_steinerTreeComparability

-- One edge on two vertices: `3` is the hub, `2` its leaf and `4` the vertex of the edge.
example : network 3 2 1 [(0, 1)] =
    (5, [(0, 3, 1), (1, 3, 1), (2, 3, 1), (0, 4, 1), (1, 4, 1)], [2, 3, 4], 3) := by decide

-- A triangle has a vertex cover of size two but none of size one.
example : steinerTreeComparabilityDec (reduce (encodeKG 2 3 [true, true, true])) = true := by
  rw [← reduce_correct, vertexCoverDec, kgDec_encodeKG_eq_true]
  refine ⟨rfl, {0, 1}, rfl, fun u v h => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

example : steinerTreeComparabilityDec (reduce (encodeKG 1 3 [true, true, true])) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
  rintro ⟨-, s, hs, hc⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  have h₁ : (0 : Fin 3) = a ∨ 1 = a := by simpa using hc (v := 0) (w := 1) ⟨by decide, rfl⟩
  have h₂ : (1 : Fin 3) = a ∨ 2 = a := by simpa using hc (v := 1) (w := 2) ⟨by decide, rfl⟩
  have h₃ : (0 : Fin 3) = a ∨ 2 = a := by simpa using hc (v := 0) (w := 2) ⟨by decide, rfl⟩
  omega

-- With no edges and target zero, the leaf of the hub keeps the bound positive.
example : steinerTreeComparabilityDec (reduce (encodeKG 0 2 [false])) = true := by
  rw [← reduce_correct, vertexCoverDec, kgDec_encodeKG_eq_true]
  have h : ∀ u v : Fin 2, adjBits 2 [false] u v = false := by decide
  exact ⟨rfl, ∅, rfl, fun u v huv => absurd huv.2 (by simp [h])⟩

-- A target above the number of vertices, a missing adjacency bit and an unterminated header.
example : reduce (encodeKG 3 2 [true]) = [] ∧ reduce (encodeKG 1 2 []) = [] ∧
    reduce [true] = [] ∧ steinerTreeComparabilityDec [] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end CSLibExtTest.Complexity.NPComplete.SteinerTreeComparabilityHardness
