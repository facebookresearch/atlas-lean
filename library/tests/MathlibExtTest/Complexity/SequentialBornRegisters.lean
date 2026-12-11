/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SequentialBornRegisters
public meta import MathlibExt.Complexity.SequentialBornRegisters

import Mathlib.Tactic
open BornRegisters
private def concentrated (i j : Bool) : ℂ := if !i && j then 1 else 0
example : weight (concentrated true) = 0 := by norm_num [weight,concentrated,Fintype.sum_bool]
example : post (concentrated true) false = 0 := by norm_num [post,weight,concentrated,Fintype.sum_bool]
example : ∑ i, weight (concentrated i) = 1 := by
  rw [Fintype.sum_bool]; simp only [weight,Fintype.sum_bool]; norm_num [concentrated]
