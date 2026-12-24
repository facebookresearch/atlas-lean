/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldMemNP
meta import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Certificate checks for TENSOR RANK over a prime field -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

example (p : ℕ) (hp : p.Prime) : tensorRankPrimeFieldDec p ∈ Cslib.Complexity.NP :=
  tensorRankPrimeField_mem_NP p hp

private def input (xs : List (List (List ℕ))) (r : ℕ) := bitEncode (xs, r)

-- A single term with three one-dimensional factors, each equal to one.
private def unitTerm : List Bool :=
  let v := delimit [false]
  delimit (delimit v ++ (delimit v ++ v))

-- Unequal dimensions and a large binary bound: (2) ⊗ (1,2) ⊗ (0,2,1) over the ternary field.
private def ternaryTerm : List Bool :=
  let two := delimit [false, false]
  let one := delimit [false]
  delimit (delimit two ++ (delimit (one ++ two) ++ (delimit [] ++ two ++ one)))

#guard verify 3 (input [[[0, 1, 2], [0, 2, 1]]] (2 ^ 40), ternaryTerm)
#guard !verify 3 (input [[[0, 1, 2], [0, 2, 2]]] (2 ^ 40), ternaryTerm)
#guard verify 2 (input [[[1]]] 1, unitTerm)
#guard !verify 2 (input [[[1]]] 1, [])
#guard !verify 2 (input [[[1]]] 0, unitTerm)
#guard verify 2 (input [[[0]]] 2, unitTerm ++ unitTerm)
#guard !verify 3 (input [[[0]]] 2, unitTerm ++ unitTerm)
#guard !verify 2 (input [[[0], []]] 1, [])
#guard !verify 2 (input [[[2]]] 1, [])
#guard !verify 2 ([true], [])
#guard verify 2 (input [] 0, [])

#print axioms tensorRankPrimeField_mem_NP
