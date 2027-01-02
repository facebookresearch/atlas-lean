/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Card
import MathlibExt.NumberTheory.MallowsRepresentationDefs

/-! # Tests for Mallows labels and the Stern–Brocot parity sequence -/

namespace MetaMathlibExt

example : Fintype.card MallowsLetter = 3 := by decide

-- The two insertion rules occur at the root and its middle child.
example : mallowsLabel [] = ((1, 2), (2, 3)) ∧ mallowsLabel [.M] = ((4, 7), (3, 5)) := by
  decide

-- Although the theorem concerns irrationals, the definitions break ties to the right.
example : sternBrocotRep (1 / 2) 0 = .R ∧ sternBrocotFrac (1 / 2) 1 = (2, 3) := by
  simp [sternBrocotRep, sternBrocotFrac, sternBrocotInterval, sternBrocotChoose,
    sternBrocotChild, natPairToReal, gapMediant]

-- Following RLL visits all four parity letters, including the even left entry 4/7.
example :
    let x : ℕ → SternBrocotLetter := fun i => if i = 0 then .R else .L
    [mallowsQ x 0, mallowsQ x 1, mallowsQ x 2, mallowsQ x 3] = [.OL, .ER, .OR, .EL] ∧
      gapMediant ([.R, .L, .L].foldl sternBrocotChild ((0, 1), (1, 1))) = (mallowsLabel [.M]).1 :=
  by decide

end MetaMathlibExt
