/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.MarkedZeroExpressions

/-! # The same two required literals with different starred gaps -/

namespace CSLibExtTest.MarkedZeroExpressions

open MarkedZeros

-- A third zero is harmless only with loose gaps. There are three different pairs, not
-- merely three accepting Boolean values or three unconstrained positions in the input.
example : let w := [false,true,false,true,false]
    w ∈ (expression true 2).matches' ∧ w ∉ (expression false 2).matches' ∧
    (placements true 2 w).card = 3 := by
  dsimp only
  simp only [← RegularExpression.rmatch_iff_matches']; decide

example : let w := [true,false,false,true]
    w ∈ (expression false 2).matches' ∧ (placements false 2 w).card = 1 ∧
    (placements true 2 w).card = 1 := by
  dsimp only
  simp only [← RegularExpression.rmatch_iff_matches']; decide

-- Zero literals leave just the gap. With no zeros present, the unique placement is empty.
example : [] ∈ (expression false 0).matches' ∧ (placements true 0 []).card = 1 ∧
    [false] ∉ (expression false 0).matches' ∧ [false] ∈ (expression true 0).matches' := by
  simp only [← RegularExpression.rmatch_iff_matches']; decide

end CSLibExtTest.MarkedZeroExpressions
