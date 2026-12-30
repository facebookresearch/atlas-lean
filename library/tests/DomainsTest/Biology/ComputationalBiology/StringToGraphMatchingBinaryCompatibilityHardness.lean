/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingBinaryCompatibilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests of the SAT reduction to binary compatibility
-/

open Cslib.CookLevin Cslib.Complexity MetaMathlibExt.BitstringEncoding
open Domains.Biology.ComputationalBiology.StringToGraphMatching
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

example : PolyManyOneRed satDec (compatibilityDec Bool) :=
  polyManyOneRed_satDec_binaryCompatibilityDec

-- The empty input lacks even a clause count. It is not the code of the empty formula.
example : satToBinaryCompatibility [] = bitEncode
    ((2, [], [[false, false], [false, false]], [true, false, false, true]) :
      CompatibilityInstance Bool) := by rfl

example : compatibilityDec Bool (satToBinaryCompatibility []) = false := by
  rw [← satDec_eq_binaryCompatibility]
  exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- With no clauses there is just one vertex, which is both endpoints of the path.
example : satToBinaryCompatibility (encodeCNF []) =
    bitEncode ((1, [], [[false]], [true]) : CompatibilityInstance Bool) := by rfl

example : compatibilityDec Bool (satToBinaryCompatibility (encodeCNF [])) = true := by
  rw [← satDec_eq_binaryCompatibility, DenseSAT.ToBinary.satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

-- A positive literal gives a detour from vertex 3 via the clause vertex 0 to vertex 4.
example : satToBinaryCompatibility (encodeCNF [[(0, true)]]) = bitEncode
    ((7, [(1, 2), (1, 5), (2, 6), (5, 6), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4),
      (3, 0), (0, 4)], List.replicate 7 (List.replicate 7 false), binaryQuery 7) :
      CompatibilityInstance Bool) := by
  simp only [satToBinaryCompatibility, decodeCNF_encodeCNF]
  rfl

-- A well-formed but contradictory input is rejected too.
example : compatibilityDec Bool
    (satToBinaryCompatibility (encodeCNF [[(2, true)], [(2, false)]])) = false := by
  rw [← satDec_eq_binaryCompatibility, Bool.eq_false_iff, ne_eq,
    DenseSAT.ToBinary.satDec_encodeCNF]
  simp [CNFSat]
