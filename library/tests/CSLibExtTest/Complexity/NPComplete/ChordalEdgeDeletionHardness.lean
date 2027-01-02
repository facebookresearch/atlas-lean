/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # Tests for the reduction from SAT to CHORDAL EDGE DELETION -/

namespace CSLibExtTest.Complexity.NPComplete.ChordalEdgeDeletionHardness

open MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

-- The reduction transfers NP-hardness from SAT.
example : NPHard chordalEdgeDeletionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_chordalEdgeDeletion

-- One edge joined to two independent vertices, and an edgeless graph with no vertices.
example : target 2 2 1 1 [(0, 1)] = (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)], 3) := by decide

example : target 0 2 3 0 [] = (2, [], 3) := by decide

-- Two adjacent vertices form a clique of two vertices.
example : chordalEdgeDeletionDec (convertGraph (isToVc (encodeKG 2 2 [true]))) = true := by
  rw [← convertGraph_correct rfl, cliqueDec, kgDec_encodeKG_eq_true]
  refine ⟨rfl, Finset.univ, ⟨fun u _ v _ huv => ⟨huv, ?_⟩, by simp⟩⟩
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide

-- Without the edge the same budget does not suffice.
example : chordalEdgeDeletionDec (convertGraph (isToVc (encodeKG 2 2 [false]))) = false := by
  rw [← convertGraph_correct rfl, Bool.eq_false_iff, ne_eq, cliqueDec, kgDec_encodeKG_eq_true]
  rintro ⟨-, s, hs⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.card_eq
  have h := (hs.isClique (by simp) (by simp) huv).2
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | exact absurd h (by decide)

-- A clique larger than the graph is not a yes-instance: the output does not decode.
example : convertGraph (isToVc (encodeKG 3 2 [true])) = [] :=
  convertGraph_encodeKG 1 (n := 0) (bits := []) rfl

example : chordalEdgeDeletionDec [] = false := rfl

-- An undecodable SAT input becomes the empty string as well.
example : convertGraph (isToVc (reduceClique [])) = [] :=
  convertGraph_encodeKG 1 (n := 0) (bits := []) rfl

-- A formula becomes a yes-instance exactly when it is satisfiable.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ φ : CNF, chordalEdgeDeletionDec (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chordalEdgeDeletion
  exact ⟨f, hf, fun φ => by rw [← h, satDec_encodeCNF]⟩

end CSLibExtTest.Complexity.NPComplete.ChordalEdgeDeletionHardness
