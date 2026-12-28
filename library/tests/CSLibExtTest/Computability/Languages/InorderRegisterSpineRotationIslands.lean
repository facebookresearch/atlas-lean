/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands
public meta import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands

import Mathlib.Tactic
open RegisterIslands Tree

example : reg (fork (fork leaf leaf) (fork leaf leaf)) = 2 := by decide

private def gap (n : ℕ) := if n = 2 then leaf else fork leaf leaf
example : reads 2 gap 0 [true,true,true] ∧ reads 2 gap 0 [false,false,false] := by
  have lo j : reg (gap j) ≤ 1 := by unfold gap; split_ifs <;> decide
  constructor <;> apply (terminal 1 gap lo 0 _).mpr <;> decide +kernel

-- `shape` peels from the left on `false` and from the right on `true`.
example : shape [false, true] = fork leaf (fork (fork leaf leaf) leaf) := by decide

-- A spine with three peel bits has five leaves, two more than the peel bits.
example : size (shape [true, false, true]) = 5 := by decide

-- `graft` hands gap indices to the leaves from left to right.
private def row (n : ℕ) : Tree := if n = 1 then fork leaf leaf else leaf
example : graft row 0 (fork leaf (fork leaf leaf)) = fork leaf (fork (fork leaf leaf) leaf) := by
  decide

-- `plant` grafts the gap row into the spine; here only gap 1 is a fork.
example : plant row 0 [false] = fork leaf (fork (fork leaf leaf) leaf) := by decide
