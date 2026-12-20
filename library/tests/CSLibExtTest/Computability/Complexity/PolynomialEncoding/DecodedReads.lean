/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedReads

/-! # Examples for polynomial-time reads and tests on decoded data -/

namespace CSLibExtTest.Computability.Complexity.PolynomialEncoding.DecodedReads

open Cslib.Complexity.PolynomialEncoding.DecodedReads
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

-- The noncanonical payload `[false]` denotes two. At that index we can read the third
-- Boolean of a list, or the chosen default when the list has just two entries.
example : ∃ r : List Bool → List Bool, IsPolyTime r ∧
    bitDecode (r (delimit [false] ++ bitEncode [true, true, false])) = some false ∧
    bitDecode (r (delimit [false] ++ bitEncode [true, true])) = some true := by
  have h := Reads.input (A := ℕ × List Bool)
  obtain ⟨r, hr, he⟩ := h.snd.get h.fst true
  exact ⟨r, hr, he _ (2, [true, true, false]) (by decide), he _ (2, [true, true]) (by decide)⟩

-- Each row has an element below the common threshold, with the threshold retained
-- through both list traversals.
example : Tests fun z : ℕ × List (List ℕ) => ∀ row ∈ z.2, ∃ n ∈ row, n < z.1 := by
  apply Tests.all Reads.input.snd
  apply Tests.any Reads.input.snd
  exact Tests.lt Reads.input.snd Reads.input.fst.fst.fst

end CSLibExtTest.Computability.Complexity.PolynomialEncoding.DecodedReads
