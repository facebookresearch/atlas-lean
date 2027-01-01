/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringByCliquesComplete

/-! # COVERING BY CLIQUES is NP-complete: the two halves of the statement -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

example : coveringByCliquesDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  coveringByCliques_npComplete.1

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L coveringByCliquesDec :=
  coveringByCliques_npComplete.2 L hL

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
