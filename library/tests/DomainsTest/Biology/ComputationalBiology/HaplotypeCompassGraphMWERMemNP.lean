/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWERMemNP

/-! # Tests for the MWER certificate verifier -/

namespace DomainsTest.HaplotypeCompassGraphMWER

open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
open MetaMathlibExt.BitstringEncoding

example : mwerDec ∈ Cslib.Complexity.NP := mwer_mem_NP

private def check (m : ℕ) (rs : List (List ℕ)) (K : ℕ) (w : List Bool) : Bool :=
  verify (bitEncode (m, rs, K), w)

-- Reject a broken frame, a short row, an invalid allele and a short certificate.
example : verify ([true], []) = false := by decide
example : check 2 [[0]] 1 [false, false] = false := by decide
example : check 1 [[3]] 1 [false] = false := by decide
example : check 2 [[0, 1]] 0 [false] = false := by decide

-- With no rows the width need not fit in the witness bound.
example : check 1000000 [] 0 [] = true := by decide

-- A tied edge costs nothing. Rewrite the abstract frame counter before reducing the tally.
example : (bill (bitEncode [[1, 0], [1, 1]]) [true, false]).length = 0 := by
  simp only [bill, charge, votes, row_count (bitDecode_bitEncode _)]
  decide

-- Each edge of this conflicting triangle has absolute weight one. The constant phasing
-- contradicts just the edge between columns zero and two; flipping the middle SNP costs three.
private def triangle := [[0, 0, 2], [2, 0, 0], [0, 2, 1]]

example : (bill (bitEncode triangle) [false, false, false]).length = 1 := by
  simp only [bill, charge, votes, row_count (bitDecode_bitEncode _)]
  decide

example : (bill (bitEncode triangle) [false, true, false]).length = 3 := by
  simp only [bill, charge, votes, row_count (bitDecode_bitEncode _)]
  decide

end DomainsTest.HaplotypeCompassGraphMWER
