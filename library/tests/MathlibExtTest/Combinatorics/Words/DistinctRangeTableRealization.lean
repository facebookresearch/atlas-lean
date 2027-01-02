/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.DistinctRangeTableRealization
public meta import MathlibExt.Combinatorics.Words.DistinctRangeTableRealization

open RangeKinds
private def w (i : Fin 4) := i.val%3
#guard count w 0 4 == 3
#guard count w 1 4 == 3
example : Link (count w) (0 : Fin 4) 3 := by unfold Link; decide

example (x : Fin 4 → Bool) (h : ∀ l r,l ≤ r → r ≤ 4 → count x l r=count w l r) : x 0=x 3 := by
  have link : Link (count w) (0 : Fin 4) 3 := by unfold Link; decide
  exact ((realization Bool 4 (count w)).1 x h 0 3).2 (Quot.sound (r:=@Link 4 (count w)) link)
