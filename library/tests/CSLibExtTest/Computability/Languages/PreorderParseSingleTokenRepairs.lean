/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PreorderParseSingleTokenRepairs
public meta import CSLibExt.Computability.Languages.PreorderParseSingleTokenRepairs

open PreRepair TreeFrontier TreeFrontier.Shape EqualReturns
#guard code (fork leaf leaf) == [true,false,false]
#guard height [false,false,false] == -3
example : ([false,false,false].modify 0 (!·))=code (fork leaf leaf) := rfl
example : ¬∃ t : Shape,PreRepair.code t=[false,false,false].modify 2 (!·) := by
  intro h; have m := ((repairs [false,false,false]).1 ⟨2,by decide⟩).1 h
  exact (by decide : ¬(0:Int)≤ -1) (m.2 1 (by decide))
