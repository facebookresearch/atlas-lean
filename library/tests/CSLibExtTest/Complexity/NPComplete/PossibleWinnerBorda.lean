/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PossibleWinnerBorda

/-! # Tests for the NP-completeness of POSSIBLE WINNER for Borda -/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

-- The statement, with its exact type.
example :
    possibleWinnerBordaDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L possibleWinnerBordaDec :=
  possibleWinnerBorda_npComplete

-- It is the canonical notion of NP-completeness.
example : Cslib.Complexity.NPComplete possibleWinnerBordaDec := possibleWinnerBorda_npComplete

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
