/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to containment of unions of conjunctive queries
-/

namespace CSLibExtTest.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
open MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
  (ConjunctiveQueryContainmentInstance)
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- A truncated pair frame and a complete pair frame with two undecodable queries.
example : singletonBits [true] = [] := rfl

example : unionOfConjunctiveQueriesContainmentDec (singletonBits [false]) = false := rfl

-- Only the second query has an atom. Its relation name uses the noncanonical code [false]
-- for 2, and its argument list is empty.
example : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance)
    (singletonBits (delimit [false] ++ false :: delimit (delimit [false]))) =
      some ([([], [])], [([], [(2, [])])]) := rfl

-- The second body is included in the first, but relation 0 has two different arities.
example : unionOfConjunctiveQueriesContainmentDec (singletonBits (bitEncode
    ((([], [(0, [0]), (0, [])]), ([], [(0, [])])) : ConjunctiveQueryContainmentInstance))) =
      false := by
  simp only [unionOfConjunctiveQueriesContainmentDec, decode_singletonBits, bitDecode_bitEncode,
    Option.map_some, decide_eq_false_iff_not]
  simp [WellFormed, union₁, union₂, toCQ]

-- One reduction distinguishes the empty conjunction, an empty clause and a missing SAT header.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unionOfConjunctiveQueriesContainmentDec (f (encodeCNF [])) = true ∧
    unionOfConjunctiveQueriesContainmentDec (f (encodeCNF [[]])) = false ∧
    unionOfConjunctiveQueriesContainmentDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unionOfConjunctiveQueriesContainment
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_of_decodeCNF_eq_none (x := []) rfl]
  simp [← Bool.not_eq_true, satDec_encodeCNF, CNFSat]

end CSLibExtTest.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentHardness
