/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingNPComplete

/-!
# The public result and malformed encodings

The reduction and membership proof must use the same bitstring language. A duplicate
arc is rejected even though its directed graph would be drawable.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

example : upwardPlanarityTestingDec ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP → Cslib.CookLevin.PolyManyOneRed L upwardPlanarityTestingDec :=
  upwardPlanarityTesting_npComplete

example : upwardPlanarityTestingDec
    (bitEncode ((2, [(0, 1), (0, 1)]) : UpwardPlanarityTestingInstance)) = false := by
  simp [upwardPlanarityTestingDec, bitDecode_bitEncode, WellFormed]

example : upwardPlanarityTestingDec
    (bitEncode ((1, [(0, 0)]) : UpwardPlanarityTestingInstance)) = false := by
  simp only [upwardPlanarityTestingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨_, _, h⟩, _⟩
  exact h 0 (.single (List.mem_cons_self ..))
