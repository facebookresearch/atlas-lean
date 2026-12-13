/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrescribedRetrySplitShift
import Mathlib.Tactic

-- A and B retain one of their type tickets for the whole run. Count all-miss
-- words on eight equiprobable outcomes per attempt and compare every allocation.
private def misses (a b : ℕ) :=
  ((List.replicate 48 (2:ℕ) ++ List.replicate 7 4).map (fun x => x^a)).sum *
    (([1,4] : List ℕ).map (fun x => x^b)).sum
private def winners (n : ℕ) := (List.range (n+1)).filter fun i =>
  (List.range (n+1)).all fun j => decide (misses i (n-i)≤misses j (n-j))

example : winners 3=[2] ∧ winners 6=[4,5] ∧ winners 9=[7] := by decide
