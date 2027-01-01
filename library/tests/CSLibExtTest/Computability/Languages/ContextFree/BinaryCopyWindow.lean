/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BinaryCopyWindow

/-! # Even deletions can break a square without leaving an odd word -/

namespace CSLibExtTest.BinaryCopyWindow

open _root_.BinaryCopyWindow

-- The two pumped bits straddle the old midpoint in 00110011, with an empty retained gap.
-- The shortened length is even but its first and second halves disagree.
example : ¬∃ t : List Bool, [false,false,true,false,true,true] = t ++ t :=
  deletion_breaks 2 (by decide) [false,false,true] [true] [] [false] [false,true,true]
    rfl (by decide) (by decide)

-- Both deletions can be on the right, including an empty first pumped factor.
example : ¬∃ t : List Bool, [false,false,true,true,false,false] = t ++ t :=
  deletion_breaks 2 (by decide) [false,false,true,true,false,false] [] [] [true,true] []
    rfl (by decide) (by decide)

-- The span hypothesis matters: deleting the first zero of each half preserves copying,
-- but the chosen window spans five symbols on a scale-two witness.
example : witness 2 = [false] ++ [false,true,true] ++ [false] ++ [false,true,true] ∧
    2 < ([false] ++ [false,true,true] ++ [false]).length ∧
    (∃ t : List Bool, [false,true,true] ++ [false,true,true] = t ++ t) :=
  ⟨rfl,by decide,⟨_,rfl⟩⟩

end CSLibExtTest.BinaryCopyWindow
