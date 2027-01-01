/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25

namespace MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25Wanted

example : Computable (fun l : List (ℕ × Bool) => equationRank (FreeGroup.mk l)) :=
  equationRankComputable_holds

-- A variable that disappears in free reduction contributes no generator.
example : equationRank (FreeGroup.mk [(7, true), (7, false)]) = 0 := by
  have h : FreeGroup.mk [(7, true), (7, false)] = (1 : FreeGroup ℕ) :=
    FreeGroup.toWord_eq_nil_iff.mp rfl
  rw [h]
  exact (WordCompression.highest_eq []).symm

end MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25Wanted
