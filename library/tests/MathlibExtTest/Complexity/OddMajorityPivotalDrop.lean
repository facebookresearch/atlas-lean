/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddMajorityPivotalDrop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open MathlibExt.Combinatorics.MajorityIsLeastStableAMR127Problem0009Wanted

example : boolInfluence (majority 3) 0 = 1/2 := by
  have h := (odd_majority_pivotal_drop 0 0 0).2.2.1
  have e := (odd_majority_pivotal_drop 0 0 0).1
  norm_num [Nat.centralBinom] at h e ⊢; linarith
