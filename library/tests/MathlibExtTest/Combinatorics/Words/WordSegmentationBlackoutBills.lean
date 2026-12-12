/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WordSegmentationBlackoutBills
public meta import MathlibExt.Combinatorics.Words.WordSegmentationBlackoutBills

open BlackoutParse
private def q (a b : Nat) : Option Nat := if b=a+1 then some 1 else if b=a+2 then some 5 else none
#guard bills q 0 3 3 == {3,6}
#guard bills q 3 3 0 == {0}
private def words : List Bool := [true,false,true]
private def price (_ : Nat) (u : List Bool) : Option Nat :=
  if u.length=1 then some 1 else if u.length=3 then some 5 else none
example : ¬Parse (quote words price) (fun k => k<1 ∨ 2<k) 0 3 3 := by
  intro h; have m := ((bridge words price 1 2 (by decide) (by decide) (by decide)).1 3).2 h
  revert m; decide
example : Parse (quote words price) (fun k => k<1 ∨ 2<k) 0 3 5 :=
  ((bridge words price 1 2 (by decide) (by decide) (by decide)).1 5).1 (by decide)
