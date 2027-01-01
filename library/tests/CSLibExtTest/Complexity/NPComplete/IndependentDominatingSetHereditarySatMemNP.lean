/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatMemNP

/-! # Tests for hereditary sat partition certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

open BitstringEncoding
open IndependentDominatingSet (IndependentDominatingSetInstance)

example : independentDominatingSetHereditarySatDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetHereditarySat_mem_NP

-- An edge outside the clique, with its two ends meeting different clique vertices.
example : check [(1, 0), (0, 2), (1, 3), (3, 2)] [0, 1] = true := by decide

-- The list can contain repeated occurrences of an endpoint.
example : check [(0, 1), (2, 0)] [0, 0] = true := by decide

-- The claimed clique has a missing edge.
example : check [(0, 1), (1, 2)] [0, 2] = false := by decide

-- A vertex in the complement has two distinct neighbours there.
example : check [(0, 1), (1, 2)] [] = false := by decide

-- The same triangle fails with one clique vertex but passes with two.
example : check [(0, 1), (1, 2), (2, 0)] [0] = false := by decide
example : check [(0, 1), (1, 2), (2, 0)] [0, 2] = true := by decide

private def single := bitEncode ((1, [], 1) : IndependentDominatingSetInstance)

-- The partition check rejects a truncated instance and a truncated list.
example : partitionTest [true] [] = false := by decide
example : partitionTest single [true] = false := by decide
example : partitionTest single [] = true := by decide

-- Isolate the framing, length guard and delegation to the first verifier.
example : verify 0 (fun _ => true) (single, [false]) = true := by
  simp only [verify, Polynomial.eval_zero]
  decide

example : verify 0 (fun _ => true) (single, delimit [true]) = false := by
  simp only [verify, Polynomial.eval_zero]
  decide

example : verify 0 (fun _ => true) (single, [true]) = false := by
  simp [verify, undelimit]

example : verify 0 (fun _ => false) (single, [false]) = false := by simp [verify]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
