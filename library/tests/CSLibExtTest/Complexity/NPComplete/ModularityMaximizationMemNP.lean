/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ModularityMaximizationMemNP

/-!
# Tests for MODULARITY MAXIMIZATION

A bag assigns each vertex its multiplicity, with absent vertices in cluster zero.
-/

namespace CSLibExtTest.Complexity.NPComplete.ModularityMaximizationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ModularityMaximization

private def checkBag (i : ModularityMaximizationInstance) (l : List ℕ) :=
  verifyModularity (bitEncode i, bitEncode l)

private theorem validBag_iff (i : ModularityMaximizationInstance) (l : List ℕ) :
    checkBag i l = true ↔ WellFormed i ∧
      scaledTest i.2.1.length (sameCount i.2.1 (fun v => l.count v))
        (sameCount (edgeEnds i.2.1 ×ˢ edgeEnds i.2.1) (fun v => l.count v))
        i.2.2.1.1 i.2.2.1.2 i.2.2.2 := by
  simp only [checkBag, verifyModularity, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact modularityFields_iff (bitDecode_bitEncode i) (bitDecode_bitEncode l)

-- Two separate edges attain 1/2 even with many isolated vertices. Merging them gives zero.
example : checkBag (2 ^ 60, [(0, 1), (2, 3)], (1, 0), 2) [2, 3] = true := by
  rw [validBag_iff, WellFormed, scaledTest]
  decide

example : checkBag (4, [(0, 1), (2, 3)], (1, 0), 2) [] = false := by
  rw [← Bool.not_eq_true, validBag_iff, WellFormed, scaledTest]
  decide

-- On a path the two volumes are three and one, and the score is exactly -1/8.
example : checkBag (3, [(0, 1), (1, 2)], (0, 1), 8) [2] = true := by
  rw [validBag_iff, WellFormed, scaledTest]
  decide

example : checkBag (3, [(0, 1), (1, 2)], (0, 1), 9) [2] = false := by
  rw [← Bool.not_eq_true, validBag_iff, WellFormed, scaledTest]
  decide

-- A reversed duplicate and a zero denominator each fail the graph check.
example : checkBag (2, [(0, 1), (1, 0)], (0, 0), 1) [] = false := by
  rw [← Bool.not_eq_true, validBag_iff, WellFormed, scaledTest]
  decide

example : checkBag (2, [(0, 1)], (0, 0), 0) [] = false := by
  rw [← Bool.not_eq_true, validBag_iff, WellFormed, scaledTest]
  decide

example : verifyModularity ([true], []) = false := rfl

example : modularityMaximizationDec ∈ Cslib.Complexity.NP := modularityMaximization_mem_NP

end CSLibExtTest.Complexity.NPComplete.ModularityMaximizationMemNP
