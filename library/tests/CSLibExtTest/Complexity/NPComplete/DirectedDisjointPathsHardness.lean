/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedDisjointPathsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to DIRECTED DISJOINT PATHS
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsHardness

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

example : NPHard directedDisjointPathsDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_directedDisjointPaths

-- One map accepts a satisfiable formula and rejects a contradictory formula and a bit string that
-- encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    directedDisjointPathsDec (f (encodeCNF [[(0, true), (3, false)], [(3, true)]])) = true ∧
    directedDisjointPathsDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    directedDisjointPathsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_directedDisjointPaths
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(3, true)] (by simp)
    have h₂ := hv [(3, false)] (by simp)
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

-- All conflicts between the colors `a` of vertex `0` and `b` of vertex `1`.
private def allPairs : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun a => (List.range 3).map fun b => (a, 3 + b)

-- With every pair of colors in conflict the network has no disjoint paths.
example : directedDisjointPathsDec (bitEncode (network ([true], allPairs))) = false := by
  rw [Bool.eq_false_iff, ne_eq, network_correct (by decide)]
  rintro ⟨c, hc⟩
  refine hc (c 0, 3 + c 1) ?_ ⟨⟨0, by simp⟩, ⟨1, rfl⟩⟩
  simp [allPairs]

-- Leaving out the conflict between the colors `2` and `2` gives disjoint paths.
example : directedDisjointPathsDec (bitEncode (network ([true], allPairs.dropLast))) = true := by
  rw [network_correct (by decide)]
  refine ⟨fun _ => 2, ?_⟩
  rintro ⟨a, b⟩ hab ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  simp [allPairs, List.range_succ] at hab
  simp at hu hv
  omega

end CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsHardness
