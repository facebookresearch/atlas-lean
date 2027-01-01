/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PartialWordPeriodCompletionFibers
public meta import MathlibExt.Combinatorics.Words.PartialWordPeriodCompletionFibers

open PeriodFill
private def w (i : Fin 5) : Option Bool := if i.val=0 then some false else none
#guard (pinned w 3).card == 1
example : Nat.card {x : Fin 5 → Bool // Fits w 3 x}=4 := by
  rw [count w 3 (by decide) (by decide)]; decide
private def conflict (i : Fin 4) : Option Bool :=
  if i.val=0 then some false else if i.val=2 then some true else none
example : Nat.card {x : Fin 4 → Bool // Fits conflict 2 x}=0 := by
  rw [count conflict 2 (by decide) (by decide)]; decide
