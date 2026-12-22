/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntersectionTableRank
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (n : ℕ) : (Matrix.of (fun X Y : Finset (Fin n) =>
    ∑ U ∈ (X∩Y).powerset, (if U=∅ then (1:ℝ) else 0))).rank = 1 := by
  have e := intersection_table_rank n (fun U => if U=∅ then (1:ℝ) else 0)
  have one : (univ.filter fun x : Finset (Fin n) => x=∅) = {∅} := by ext; simp
  simpa [one] using e
