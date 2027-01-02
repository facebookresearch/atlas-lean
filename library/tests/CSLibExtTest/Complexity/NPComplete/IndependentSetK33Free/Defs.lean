/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
open MetaMathlibExt.BitstringEncoding

example : ¬ WellFormed (2, [(0, 1), (1, 0)], 1) := by
  intro h
  exact (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)

example : ¬ WellFormed (1, [], 0) := by
  intro h
  exact (Nat.lt_irrefl 0) h.2.2.1

example : independentSetK33FreeDec [] = false := by
  unfold independentSetK33FreeDec
  rfl
