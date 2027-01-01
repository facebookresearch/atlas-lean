/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Matching

/-! The identity preserves every vertex. Verifying the prefix criterion
on two nested supports also checks that its orientation is correct. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (H : Subgroup Γ) (v : List Bool) : Matches (1 : MulAut H) v v :=
  matches_of_mem fun _ => Iff.rfl

example (s : MulAut branch) (v w : List Bool) (h : Matches s [true] v)
    (k : Matches s [true, false] w) : v <+: w := (h.prefix k).mpr (by simp)
