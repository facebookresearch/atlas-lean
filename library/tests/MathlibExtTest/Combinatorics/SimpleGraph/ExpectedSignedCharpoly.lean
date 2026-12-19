/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ExpectedSignedCharpoly
import all MathlibExtTest.Combinatorics.SimpleGraph.MatchingPolynomial

open Polynomial SimpleGraph
open scoped BigOperators

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))

-- Unlike the unsigned forest identity, the mean identity holds on a graph with a cycle.
example : (𝔼 s : triangle.EdgeLabeling Bool, (s.signAdjMatrix ℚ).charpoly) = X ^ 3 - 3 * X := by
  rw [expected_signAdjMatrix_charpoly_eq_matchingPolynomial, matchingPolynomial_top_three]
  simp

-- A single negative edge changes the constant coefficient by four; neither signing alone
-- gives the mean polynomial. The same sign must appear in both entries for that edge.
private def negativeEdge : triangle.EdgeLabeling Bool :=
  fun e => decide (e.val = s((0 : Fin 3), 1))

example : (negativeEdge.signAdjMatrix ℚ).charpoly = X ^ 3 - 3 * X + 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [triangle, EdgeLabeling.signAdjMatrix, EdgeLabeling.get, negativeEdge, Sym2.eq_iff]
  ring

example : (EdgeLabeling.signAdjMatrix (G := triangle) (fun _ => false) ℚ).charpoly =
    X ^ 3 - 3 * X - 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [EdgeLabeling.signAdjMatrix, EdgeLabeling.get]
  ring

-- With no edges there is exactly one signing, even on the graph with no vertices.
example (n : ℕ) : (𝔼 s : (⊥ : SimpleGraph (Fin n)).EdgeLabeling Bool,
    (s.signAdjMatrix ℚ).charpoly) = X ^ n := by
  rw [expected_signAdjMatrix_charpoly_eq_matchingPolynomial, matchingPolynomial_bot]
  simp
